import MojoGrimoireProofs.Check.InitializerCases
import MojoGrimoireProofs.Soundness.DestroyPart
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.ReceiverShape

/-!
The receiver of an initializer while it is built. A partly initialized
struct holds its declared field slots, with the same names and types. A
blank struct with fields owns all of those slots, including the slots of
nested structs with fields. An uninitialized scalar or a struct with no
fields has no field slot of its own.

The blank `out self` that a construction allocates has this shape
(`allocateInitializer_of_check`), binding it to `self` changes nothing in
the store (`bindOutReceiver`), and writing a whole value at a declared
field path keeps the shape and spares every other part
(`InitializerValue.writeField_of_check`).

`ReceiverShape` defines the common layout. `ReceiverPath` relates the
layout after a write to the paths that remain uninitialized.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

mutual
/-- A whole value can fill an initializer slot at the same type. -/
theorem WholeValue.initializerValue {prog : Program} : {t : Ty} → {v : Value} →
    WholeValue prog t v → InitializerValue prog t v
  | _, _, .scalar typed => .scalar typed
  | _, _, .struct found fields => .struct found (WholeFields.initializerFields fields)

/-- A list of whole fields can fill the fields of an initializer slot. -/
theorem WholeFields.initializerFields {prog : Program} : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → WholeFields prog ds fs → InitializerFields prog ds fs
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (WholeValue.initializerValue head) (WholeFields.initializerFields tail)
end

/-- The declared names of the fields under construction, in order. -/
theorem InitializerFields.names {prog : Program} : {ds : List (Name × Ty)} →
    {fs : List (Name × Value)} → InitializerFields prog ds fs → fs.map Prod.fst = ds.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons _ tail => congrArg (List.cons _) (InitializerFields.names tail)

/-- Replacing a field that is not there leaves the fields as they are. -/
theorem preserveOtherFields (fs : List (Name × Value)) {f : Name}
    (fresh : f ∉ fs.map Prod.fst) (w : Value) :
    (fs.map fun (g, u) => if g == f then (g, w) else (g, u)) = fs := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id fs)
  rintro ⟨g, u⟩ mem
  have ne : g ≠ f := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨(g, u), mem, rfl⟩)
  simp [beq_false_of_ne ne]

/-- Changing a known field of the initializer keeps the same ordered,
typed fields when the replacement has the field's type. -/
theorem InitializerFields.modify {prog : Program} {f : Name} {u : Ty} {change : Value → Option Value}
    (update : ∀ old, InitializerValue prog u old → ∃ w, change old = some w ∧ InitializerValue prog u w) :
    {ds : List (Name × Ty)} → {fs : List (Name × Value)} → InitializerFields prog ds fs →
    (ds.find? (·.1 == f)).map (·.2) = some u → (ds.map Prod.fst).Nodup →
    ∃ old w, fs.lookup f = some old ∧ change old = some w ∧
      InitializerFields prog ds (fs.map fun (g, v) => if g == f then (g, w) else (g, v))
  | _, _, .nil, declared, _ => by simp at declared
  | _, _, .cons (x := x) (v := v) (fs := fs) head tail, declared, distinct => by
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases same : x = f
    · subst same
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at declared
      subst declared
      obtain ⟨w, changed, newHead⟩ := update v head
      have fresh : x ∉ fs.map Prod.fst := tail.names ▸ distinct.1
      refine ⟨v, w, by simp [List.lookup], changed, ?_⟩
      simp only [List.map_cons, beq_self_eq_true, ite_true, preserveOtherFields fs fresh w]
      exact .cons newHead tail
    · simp only [List.find?_cons, beq_false_of_ne same] at declared
      obtain ⟨old, w, look, changed, fields⟩ :=
        InitializerFields.modify update tail declared distinct.2
      refine ⟨old, w, by simp [List.lookup, beq_false_of_ne (Ne.symm same), look], changed, ?_⟩
      simp only [List.map_cons, beq_false_of_ne same, Bool.false_eq_true, ite_false]
      exact .cons head fields

/-- Making the blank of the type `t` leaves the store as it is and gives
a blank value of the receiver's shape. -/
abbrev BlankExecution (prog : Program) (fuel : Nat) (t : Ty) : Prop :=
  ∀ m : Machine, Executes (blankOf prog fuel t) m (fun v store =>
    InitializerValue prog t v ∧ v.empty = true ∧ store = m.store)

/-- Making the blanks of the declared fields `ds`, each of whose types
makes a blank (`BlankExecution`), gives blank fields of that shape. -/
theorem initializeBlankFields {prog : Program} {fuel : Nat} :
    ∀ (ds : List (Name × Ty)), (∀ f t, (f, t) ∈ ds → BlankExecution prog fuel t) →
    ∀ m : Machine, Executes (ds.mapM fun (f, t) => do pure (f, ← blankOf prog fuel t)) m
      (fun fs store => InitializerFields prog ds fs ∧ Value.emptyFields fs = true ∧ store = m.store)
  | [], _, _ => Executes.pure ⟨.nil, rfl, rfl⟩
  | (f, t) :: ds, blank, m => by
    rw [List.mapM_cons]
    apply Executes.bind (Executes.bind (blank f t (.head _) m) fun w m' hw =>
      Executes.pure (post := fun (p : Name × Value) store =>
        p.1 = f ∧ InitializerValue prog t p.2 ∧ p.2.empty = true ∧ store = m.store)
        ⟨rfl, hw.1, hw.2.1, hw.2.2⟩)
    intro field next head
    apply Executes.bind (initializeBlankFields ds (fun g u mem => blank g u (.tail _ mem)) next)
    intro fs _ tail
    rcases field with ⟨g, w⟩
    obtain ⟨rfl, typed, empty, store⟩ := head
    exact Executes.pure ⟨.cons typed tail.1, by simp [Value.emptyFields, empty, tail.2.1],
      tail.2.2.trans store⟩

/-- Fields of the receiver's shape are empty exactly when their
declarations are. -/
theorem InitializerFields.sameEmpty {prog : Program} {ds : List (Name × Ty)}
    {fs : List (Name × Value)} (fields : InitializerFields prog ds fs) : fs.isEmpty = ds.isEmpty := by
  cases fields <;> rfl

/-- After binding the other parameters, an `out self` parameter binds the
same reference as a non-owned receiver. Binding it needs no initialized
value and adds no change to the store. -/
theorem bindOutReceiver {prog : Program} {fuel : Nat} {s : Name} {r : Ref} {params : List Param}
    {args : List Arg} {m : Machine} {post : Env → Array Value → Prop}
    (tail : Executes (bindParams prog fuel params args) m post) :
    Executes (bindParams prog fuel (⟨.out, "self", .struct s⟩ :: params) (.place r :: args)) m
      (fun env store => ∃ rest, env = ("self", ⟨r, false, .struct s, false⟩) :: rest ∧ post rest store) := by
  rw [bindParams]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    pure_bind]
  apply tail.bind
  intro rest next bound
  exact Executes.pure ⟨rest, rfl, bound⟩

end MojoGrimoire.Soundness
