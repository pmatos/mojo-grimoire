import MojoGrimoire.Check.State
import MojoGrimoire.Check.EnvCases

/-!
How the uninitialized parts of a variable follow the assignments to its
parts. A path is declared when each of its fields is a field of the struct
at its depth. When a part is initialized (`initPart`), every declared part
apart from it that was uninitialized stays covered by an uninitialized
part at it or above it: an uninitialized part above the assignment is
split into the siblings on the way down, and one of them covers the
untouched part. A part that is initialized has no uninitialized part above
or below it.

`Soundness/ReceiverPath.lean` uses these facts to relate the receiver of
an initializer to its uninitialized parts. The body of an initializer,
step 2b of #34 (`34-2b-body`), uses them in the shared proof.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Each component of a field path occurs in the declaration at that depth. -/
def DeclaredPath (prog : Program) (t : Ty) : Path → Prop
  | [] => True
  | f :: rest => f ∈ fieldNames prog t ∧ DeclaredPath prog (partTy prog t [f]) rest

/-- A field that a declaration list gives a type is one of its names. -/
theorem fieldName_of_declared {ds : List (Name × Ty)} {f : Name} {u : Ty}
    (typed : (ds.find? (·.1 == f)).map (·.2) = some u) : f ∈ ds.map Prod.fst := by
  obtain ⟨ft, lookup, _⟩ := Option.map_eq_some_iff.mp typed
  exact List.mem_map.mpr ⟨ft, List.mem_of_find?_eq_some lookup, by simpa using List.find?_some lookup⟩

/-- A found field occurs among the names of its declaring struct. -/
theorem fieldName_of_typedField {prog : Program} {s f : Name} {sd : StructDecl} {u : Ty}
    (found : findStruct prog s = some sd) (typed : fieldTy sd f = some u) :
    f ∈ fieldNames prog (.struct s) := by
  simpa [fieldNames, found] using fieldName_of_declared (fieldTy_some.mp typed)

/-- Traversing one known field uses its declared type. -/
theorem partTy_single_field {prog : Program} {s f : Name} {sd : StructDecl} {u : Ty}
    (found : findStruct prog s = some sd) (typed : fieldTy sd f = some u) :
    partTy prog (.struct s) [f] = u := by
  simp [partTy, fieldOf_found found typed]

/-- The type of a part is found one field at a time. -/
theorem partTy_step (prog : Program) (t : Ty) (f : Name) (rest : Path) :
    partTy prog t (f :: rest) = partTy prog (partTy prog t [f]) rest := by
  cases h : fieldOf prog t f with
  | ok u => simp [partTy, h]
  | error bad =>
    simp only [partTy, h]
    cases rest <;> rfl

/-- What follows the prefix `pre` of a declared path is declared at the
type that `pre` reaches. -/
theorem DeclaredPath.drop {prog : Program} : ∀ (pre tail : Path) {t : Ty},
    DeclaredPath prog t (pre ++ tail) → DeclaredPath prog (partTy prog t pre) tail
  | [], _, _, h => h
  | f :: pre, tail, t, h => by
    rw [partTy_step]
    exact DeclaredPath.drop pre tail h.2

/-- Putting the same path in front of both sides keeps a prefix. -/
theorem prefix_prepend (pre : Path) {q p : Path} (h : q <+: p) : pre ++ q <+: pre ++ p := by
  obtain ⟨tail, rfl⟩ := h
  simpa only [List.append_assoc] using List.prefix_append (pre ++ q) tail

/-- When the part `write` of a part of type `t` is initialized, a
declared part `blank` apart from it is covered by one of the remaining
uninitialized parts. -/
theorem remainder_covers {prog : Program} : ∀ (write blank : Path) {t : Ty},
    DeclaredPath prog t blank → ¬ write <+: blank → ¬ blank <+: write →
    ∃ covered ∈ remainder prog t write, covered <+: blank
  | [], _, _, _, apart, _ => (apart List.nil_prefix).elim
  | _ :: _, [], _, _, _, apart => (apart List.nil_prefix).elim
  | f :: write, g :: blank, t, declared, firstApart, secondApart => by
    have parts : remainder prog t (f :: write) =
        ((fieldNames prog t).filter (· != f)).map ([·]) ++
        (remainder prog (partTy prog t [f]) write).map (f :: ·) := by
      cases h : fieldOf prog t f <;> simp [remainder, partTy, h]
    rw [parts]
    by_cases same : f = g
    · subst g
      obtain ⟨old, mem, prior⟩ := remainder_covers write blank declared.2
        (fun h => firstApart (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        (fun h => secondApart (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      exact ⟨f :: old, List.mem_append_right _ (List.mem_map.mpr ⟨old, mem, rfl⟩),
        List.cons_prefix_cons.mpr ⟨rfl, prior⟩⟩
    · have sibling : g ∈ (fieldNames prog t).filter (· != f) :=
        List.mem_filter.mpr ⟨declared.1, by simp [Ne.symm same]⟩
      exact ⟨[g], List.mem_append_left _ (List.mem_map.mpr ⟨g, sibling, rfl⟩), List.prefix_append [g] blank⟩

/-- Initializing a field retains an uninitialized prefix for a declared
field path apart from the write. When the old marker also covered the
write, the sibling marker in its remainder continues to cover this path. -/
theorem initPart_preserves_cover {prog : Program} {t : Ty} {us : List Path} {write blank : Path}
    (declared : DeclaredPath prog t blank) (firstApart : ¬ write <+: blank) (secondApart : ¬ blank <+: write)
    (covered : ∃ pre ∈ us, pre <+: blank) : ∃ pre ∈ initPart prog us t write, pre <+: blank := by
  obtain ⟨pre, member, prior⟩ := covered
  let keep := us.filter (!write.isPrefixOf ·)
  have survives : pre ∈ keep := List.mem_filter.mpr ⟨member, by
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun h => firstApart ((List.isPrefixOf_iff_prefix.mp h).trans prior))⟩
  change (∃ pre ∈ (match keep.find? (·.isPrefixOf write) with
    | none => keep
    | some split => keep.erase split ++ (remainder prog (partTy prog t split) (write.drop split.length)).map
        (split ++ ·)), pre <+: blank)
  split
  · exact ⟨pre, survives, prior⟩
  · rename_i split found
    by_cases same : pre = split
    · subst split
      have writeAbove := List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun u : Path => u.isPrefixOf write) found)
      obtain ⟨wTail, rfl⟩ := writeAbove
      obtain ⟨bTail, rfl⟩ := prior
      obtain ⟨remaining, mem, covers⟩ := remainder_covers wTail bTail (DeclaredPath.drop pre bTail declared)
        (fun h => firstApart (prefix_prepend pre h)) (fun h => secondApart (prefix_prepend pre h))
      exact ⟨pre ++ remaining, List.mem_append_right _ (List.mem_map.mpr
        ⟨remaining, by simpa only [List.drop_left] using mem, rfl⟩), prefix_prepend pre covers⟩
    · exact ⟨pre, List.mem_append_left _ ((List.mem_erase_of_ne same).mpr survives), prior⟩

/-- A definitely initialized path has no pending marker covering a
descendant. -/
theorem initialized_noCoveredDescendant {pending : List Path} {root tail : Path}
    (ready : initialized pending root = true) (cover : ∃ p ∈ pending, p <+: root ++ tail) : False := by
  obtain ⟨p, mem, below⟩ := cover
  have far := List.all_eq_true.mp ready p mem
  rcases List.prefix_or_prefix_of_prefix below (List.prefix_append root tail) with ancestor | descendant
  · simp [List.isPrefixOf_iff_prefix.mpr ancestor] at far
  · simp [List.isPrefixOf_iff_prefix.mpr descendant] at far

end MojoGrimoire.Check
