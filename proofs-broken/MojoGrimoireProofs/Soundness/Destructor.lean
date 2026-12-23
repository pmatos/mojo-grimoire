import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Soundness.DestroyPart
import MojoGrimoireProofs.Soundness.ScalarOperand
import MojoGrimoireProofs.Soundness.StructValue

/-!
Destroying complete values whose structs may have destructors. A
destructor runs from a cell of its own, which holds the value. The results
assume that every destructor is safe with less fuel than the destruction
has, as the proofs about calls assume of functions: its body changes
nothing outside that cell (`SafeDestructors`). Under that assumption,
destroying a value changes no part of the store, whatever its destructors
print and allocate. The results hold for any
relation between types and complete values whose parts are complete too
(`Wholes`), and the whole values of the struct fragment are such a relation
(`WholeValue.wholes`). The drops that start the body of a destructor destroy fields
of `self`, each complete, and leave the others as they were.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

/-- `W t v` relates types to complete values of the program `prog`: such a
value can be read all the way down; one of a struct type is a struct with
the declared fields, in order, each a complete value of its declared type;
and the elements of a list are complete values too. -/
structure Wholes (prog : Program) (W : Ty → Value → Prop) : Prop where
  initialized : ∀ {t v}, W t v → v.initialized = true
  struct : ∀ {s v}, W (.struct s) v → ∃ fs, v = .struct s fs
  fields : ∀ {t s fs}, W t (.struct s fs) → t = .struct s ∧ ∃ sd, findStruct prog s = some sd ∧
    fs.map Prod.fst = sd.fields.map Prod.fst ∧ ∀ x d, (x, d) ∈ fs.zip sd.fields → W d.2 x.2
  elems : ∀ {t es}, W t (.list es) → ∀ e ∈ es, ∃ u, W u e

/-- Each field of a complete struct value is a complete value. -/
theorem Wholes.each {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {t : Ty} {s : Name}
    {fs : List (Name × Value)} (whole : W t (.struct s fs)) : ∀ x ∈ fs, ∃ u, W u x.2 := by
  obtain ⟨-, sd, -, names, typed⟩ := rel.fields whole
  intro x mem
  have same : fs.length = sd.fields.length := by simpa using congrArg List.length names
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
  refine ⟨(sd.fields[i]'(same ▸ lt)).2, typed _ _ ?_⟩
  exact List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_zip, ← same] using lt, by simp⟩

/-- A program with no `__deinit__` has only safe destructors. -/
theorem SafeDestructors.none {prog : Program} (no : ∀ sd ∈ prog.structs, sd.deinit = none)
    (W : Ty → Value → Prop) (fuel : Nat) : SafeDestructors prog W fuel := by
  intro s sd body found deinit
  rw [no sd (findStruct_some found).1] at deinit
  cases deinit

/-- Destroying values in order is safe when destroying each is. -/
theorem destroyValues {α : Type} {act : α → EvalM Unit} : ∀ (xs : List α) (m : Machine),
    (∀ x ∈ xs, ∀ s : Machine, Executes (act x) s (fun _ store => Spares [] s.store store)) →
    Executes (xs.forM act) m (fun _ store => Spares [] m.store store)
  | [], _, _ => Executes.pure (Spares.refl _ _)
  | x :: xs, m, each => by
    rw [List.forM]
    exact (each x (.head _) m).bind fun _ s first =>
      (destroyValues xs s fun y mem => each y (.tail _ mem)).weaken fun _ _ rest => first.trans rest

/-- Destroying a complete value is safe at a fuel when every destructor is
safe with less, and changes no part of the store, whatever the destructors
it runs print and allocate. -/
theorem destroyComplete {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) :
    ∀ (fuel : Nat), SafeDestructors prog W fuel → ∀ {t : Ty} {v : Value}, W t v →
      Destroys (destroy prog fuel) v := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ t v whole
    exact ⟨initialized_present (rel.initialized whole), fun s => by rw [destroy]; exact Executes.out _ _⟩
  | succ n ih =>
    intro safe t v whole
    have present := initialized_present (rel.initialized whole)
    refine ⟨present, fun m => ?_⟩
    have inner {u w} (h : W u w) := ih (safe.mono (Nat.le_succ n)) h
    simp only [destroy, present, Bool.false_eq_true, ite_false]
    refine Executes.nested 3 ?_
    cases v with
    | struct s fs =>
      obtain ⟨rfl, sd, found, -, -⟩ := rel.fields whole
      simp only [rel.initialized whole, found, ite_true]
      cases deinit : sd.deinit with
      | none => exact destroyValues fs m fun x mem => let ⟨_, h⟩ := rel.each whole x mem; (inner h).2
      | some body =>
        refine Executes.bind (q := fun r store => r = ⟨m.store.size, []⟩ ∧ store = m.store.push (.struct s fs))
          (fun _ => ⟨rfl, rfl, rfl⟩) ?_
        rintro _ state ⟨rfl, pushed⟩
        have body := safe s sd body found deinit n (Nat.lt_succ_self n) state m.store.size _
          (by rw [pushed]; exact Array.getElem?_push_size) whole
        exact body.bind fun _ _ h => Executes.pure (Spares.fresh (pushed ▸ h))
    | list es => exact destroyValues es m fun e mem => let ⟨_, h⟩ := rel.elems whole e mem; (inner h).2
    | _ => exact Executes.pure (Spares.refl _ _)

/-- The struct fragment's whole values satisfy the value interface used by
destructor safety. Their declared fields are kept in order and each field
is whole. -/
theorem WholeValue.wholes (prog : Program) : Wholes prog (WholeValue prog) where
  initialized := WholeValue.initialized
  struct := by
    intro s v whole
    cases whole with
    | scalar typed => cases typed
    | struct => exact ⟨_, rfl⟩
  fields := by
    intro t s fs whole
    cases whole with
    | scalar typed => cases typed
    | struct found fields => exact ⟨rfl, _, found, fields.layout⟩
  elems := by
    intro t es whole
    cases whole with
    | scalar typed => cases typed

/-- Destroying a whole value preserves the existing store when destructors
are safe at smaller fuel. The destructor can allocate private temporary cells. -/
theorem WholeValue.destroys {prog : Program} {t : Ty} {v : Value}
    (whole : WholeValue prog t v) (fuel : Nat) (destructors : SafeDestructors prog (WholeValue prog) fuel) :
    Destroys (destroy prog fuel) v :=
  destroyComplete (WholeValue.wholes prog) fuel destructors whole

/-- Dropping a whole value clears its place and spares every part of the
store apart from that place. -/
theorem WholeValue.destroyRef {prog : Program} {t : Ty} {v : Value} {m : Machine} {r : Ref}
    (whole : WholeValue prog t v) (part : partAt m.store r = some v) (fuel : Nat)
    (destructors : SafeDestructors prog (WholeValue prog) fuel) (ifPresent : Bool) :
    Executes (Interp.destroyRef r (destroy prog fuel) ifPresent) m
      (fun _ store => Cleared [r] m.store store) :=
  destroyDue ⟨v, part, .inl (whole.destroys fuel destructors)⟩

/-- Destroying a temporary preserves the original caller store, even when
the call or destructor allocates more cells. -/
theorem WholeValue.destroyTemporary {prog : Program} {t : Ty} {v : Value}
    {original : Array Value} {m : Machine} {r : Ref} (whole : WholeValue prog t v)
    (part : partAt m.store r = some v) (caller : Spares [] original m.store)
    (temporary : original.size ≤ r.loc) (fuel : Nat)
    (destructors : SafeDestructors prog (WholeValue prog) fuel) :
    Executes (Interp.destroyRef r (destroy prog fuel) false) m
      (fun _ store => Cleared [r] m.store store ∧ Spares [] original store) := by
  refine (whole.destroyRef part fuel destructors false).weaken fun _ _ cleared => ⟨cleared, ?_⟩
  exact caller.afterFresh cleared.spares (by simpa using temporary)

/-- The place `self.f` in a destructor names the field `f` of `self`'s cell. -/
theorem selfField_located (prog : Program) (s : Name) (loc : Nat) (f : Name) (fuel : Nat) (m : Machine) :
    ReadOnly (placeRef prog fuel (selfEnv s loc) (.field (.var "self") f)) m ⟨loc, [.field f]⟩ := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    rw [placeRef]
    have self : (selfEnv s loc).lookup "self" = some ⟨⟨loc, []⟩, false, .struct s, false⟩ := rfl
    exact ReadOnly.nested 1 ((readVariableRef self prog n m).bind
      (ReadOnly.pure ({loc, path := [] ++ [.field f]} : Ref) m))

/-- A field of a complete struct value is a complete value of its declared
type. -/
theorem Wholes.field {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s f : Name} {u : Ty}
    {sd : StructDecl} {v : Value} (found : findStruct prog s = some sd) (whole : W (.struct s) v)
    (declared : fieldTy sd f = some u) : ∃ w, v.get [.field f] = some w ∧ W u w := by
  obtain ⟨fs, rfl⟩ := rel.struct whole
  obtain ⟨-, sd', found', names, typed⟩ := rel.fields whole
  rw [found] at found'
  cases found'
  obtain ⟨w, look, field⟩ := lookup_declared fs sd.fields names typed (fieldTy_some.mp declared)
  exact ⟨w, by simp [Value.get, look], field⟩

/-- Drops of distinct declared fields of `self` at the start of a block,
each conditional or not, from a cell of `self` that holds a complete value,
when every destructor is safe with less fuel: they clear those fields, and
the rest of the block runs with every other part as it was. -/
theorem destructorEntry {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s : Name}
    {sd : StructDecl} {loc : Nat} {v : Value} {m : Machine} {fields : List Name} {guarded : Place → Bool}
    {rest : List Stmt} {post : Env → Array Value → Prop} {ret : Result → Array Value → Prop} (fuel : Nat)
    (found : findStruct prog s = some sd) (slot : m.store[loc]? = some v) (whole : W (.struct s) v)
    (declared : ∀ f ∈ fields, ∃ u, fieldTy sd f = some u) (distinct : fields.Nodup) (safe : SafeDestructors prog W fuel)
    (next : ∀ n ≤ fuel, ∀ t : Machine, Cleared (fields.map fun f => ⟨loc, [.field f]⟩) m.store t.store →
      Executes (execBlock prog n false (selfEnv s loc) rest) t post ret) :
    Executes (execBlock prog fuel false (selfEnv s loc)
      (fields.map (fun f => if guarded (.field (.var "self") f) then .dropIfPresent (.field (.var "self") f)
        else .drop (.field (.var "self") f)) ++ rest)) m post ret := by
  refine dropsThen fields fuel m (fun f mem => ?_) ?_ next
  · obtain ⟨u, typed⟩ := declared f mem
    obtain ⟨w, part, field⟩ := rel.field found whole typed
    refine ⟨.field (.var "self") f, guarded (.field (.var "self") f), ?_, fun n s' => selfField_located prog s loc f n s',
      fun n lt => ⟨w, by simp [partAt, slot, part],
        .inl (destroyComplete rel n (safe.mono (Nat.le_of_lt lt)) field)⟩⟩
    cases h : guarded (.field (.var "self") f) <;> simp [dropOf]
  · exact distinct.imp fun ne => .inr (by simp [Diverge, ne, Ne.symm ne])

end MojoGrimoire.Soundness
