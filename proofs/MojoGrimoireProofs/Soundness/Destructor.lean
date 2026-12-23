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

/-- The variables that a destructor starts with: `self`, in the cell `loc`,
which the destructor does not own as a whole. -/
def selfEnv (s : Name) (loc : Nat) : Env := [("self", ⟨⟨loc, []⟩, false, .struct s, false⟩)]

/-- Every destructor of `prog` is safe to run at each fuel below `fuel`:
from a complete value of its struct in `self`'s cell, its body runs and
changes no part of the store but those of that cell. -/
def SafeDestructors (prog : Program) (W : Ty → Value → Prop) (fuel : Nat) : Prop :=
  ∀ s sd body, findStruct prog s = some sd → sd.deinit = some body → ∀ n < fuel,
    ∀ (m : Machine) (loc : Nat) (v : Value), m.store[loc]? = some v → W (.struct s) v →
      Executes (runBody prog n false (selfEnv s loc) body) m
        (fun _ store => Spares [⟨loc, []⟩] m.store store)

/-- Safety below some fuel gives safety below any smaller fuel. -/
theorem SafeDestructors.mono {prog : Program} {W : Ty → Value → Prop} {fuel k : Nat}
    (safe : SafeDestructors prog W fuel) (le : k ≤ fuel) : SafeDestructors prog W k :=
  fun s sd body found deinit n lt => safe s sd body found deinit n (Nat.lt_of_lt_of_le lt le)

/-- If the intermediate store spares the original and the next step
changes only newly allocated places, the final store spares the original. -/
theorem Spares.afterFresh {old middle new : Array Value} {rs : List Ref}
    (first : Spares [] old middle) (second : Spares rs middle new)
    (fresh : ∀ r ∈ rs, old.size ≤ r.loc) : Spares [] old new := by
  refine ⟨Nat.le_trans first.size second.size, fun q w part _ =>
    second.parts q w (first.parts q w part (by simp)) ?_⟩
  intro r mem
  obtain ⟨v, slot, _⟩ := Option.bind_eq_some_iff.mp part
  have inside := (getElem?_eq_some_iff.mp slot).choose
  exact .inl (Nat.ne_of_gt (Nat.lt_of_lt_of_le inside (fresh r mem)))

/-- A change to a cell just allocated preserves the store from before the allocation. -/
theorem Spares.fresh {store new : Array Value} {w : Value}
    (h : Spares [⟨store.size, []⟩] (store.push w) new) : Spares [] store new :=
  (Spares.push store w).afterFresh h (by simp)

/-- Destroying values in order is safe when destroying each is. -/
theorem destroyValues {α : Type} {act : α → EvalM Unit} : ∀ (xs : List α) (m : Machine),
    (∀ x ∈ xs, ∀ s : Machine, Executes (act x) s (fun _ store => Spares [] s.store store)) →
    Executes (xs.forM act) m (fun _ store => Spares [] m.store store)
  | [], _, _ => Executes.pure (Spares.refl _ _)
  | x :: xs, m, each => by
    rw [List.forM]
    exact (each x (.head _) m).bind fun _ s first =>
      (destroyValues xs s fun y mem => each y (.tail _ mem)).weaken fun _ _ rest => first.trans rest

/-- Whole fields carry the declared names in order and pair each value
with its declared type. -/
theorem WholeFields.layout {prog : Program} : {ds : List (Name × Ty)} → {fs : List (Name × Value)} →
    WholeFields prog ds fs → fs.map Prod.fst = ds.map Prod.fst ∧
      ∀ x d, (x, d) ∈ fs.zip ds → WholeValue prog d.2 x.2
  | _, _, .nil => by simp
  | _, _, .cons head tail => by
    have ih := WholeFields.layout tail
    refine ⟨by simp [ih.1], fun x d mem => ?_⟩
    rcases List.mem_cons.mp mem with entry | rest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj entry
      exact head
    · exact ih.2 x d rest

/-- Looking a field up in values that follow declared fields finds a value
for the type that the declaration finds. -/
theorem lookup_declared {W : Ty → Value → Prop} {f : Name} {u : Ty} : ∀ (fs : List (Name × Value))
    (ds : List (Name × Ty)), fs.map Prod.fst = ds.map Prod.fst → (∀ x d, (x, d) ∈ fs.zip ds → W d.2 x.2) →
    (ds.find? (·.1 == f)).map (·.2) = some u → ∃ w, fs.lookup f = some w ∧ W u w
  | _, [], _, _, found => by simp at found
  | [], _ :: _, names, _, _ => by simp at names
  | x :: fs, d :: ds, names, typed, found => by
    simp only [List.map_cons, List.cons.injEq] at names
    by_cases eq : d.1 = f
    · simp only [List.find?_cons, eq, beq_self_eq_true, Option.map_some, Option.some.injEq] at found
      exact ⟨x.2, by simp [List.lookup, names.1, eq], found ▸ typed x d (by simp)⟩
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr eq] at found
      obtain ⟨w, look, whole⟩ := lookup_declared fs ds names.2
        (fun y e mem => typed y e (List.mem_cons_of_mem _ mem)) found
      exact ⟨w, by simp [List.lookup, names.1, beq_eq_false_iff_ne.mpr (Ne.symm eq), look], whole⟩

end MojoGrimoire.Soundness
