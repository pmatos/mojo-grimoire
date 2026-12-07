import MojoGrimoire.Soundness.ListLen

/-!
Locating an element `xs[i]` of a list variable. The run locates the
variable, evaluates the index, and only then reads the list in the
variable's cell and compares the index with its length. An index out of
bounds ends the run with an error that soundness permits. The index may
call functions, which overwrite only scalars, so the list is still the one
that the variable held before.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A cell that holds a list holds it in every store that overwrites the
first: only scalars are overwritten. -/
theorem Overwrites.list {env : Env} {old new : Array Value} (h : Overwrites env old new) {i : Nat}
    {es : List Value} (slot : old[i]? = some (.list es)) : new[i]? = some (.list es) := by
  rcases h.cells i (getElem?_eq_some_iff.mp slot).choose with same | ⟨-, t, w, w', old, -, hw, -⟩
  · exact same.trans slot
  · rw [slot] at old
    cases old
    cases hw

/-- The reference `r` names a part of a cell of `store` that holds a
scalar of the type `t`. -/
def ScalarPart (store : Array Value) (t : Ty) (r : Ref) : Prop :=
  ∃ c w, store[r.loc]? = some c ∧ c.get r.path = some w ∧ ScalarValue t w

/-- The element of a list of scalars at a position that the bounds check
gives is a scalar, and the check changes nothing but may fail with an
index out of bounds. -/
theorem positionRuns {es : List Value} {u : Ty} (typed : ∀ w ∈ es, ScalarValue u w) (k : Int) (m : Machine) :
    Executes (position es.length k) m
      (fun j store => (∃ w, es[j]? = some w ∧ ScalarValue u w) ∧ store = m.store) := by
  unfold position
  split
  · rename_i inside
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    have lt : k.toNat < es.length := by omega
    exact Executes.pure ⟨⟨es[k.toNat], by simp [lt], typed _ (List.getElem_mem lt)⟩, rfl⟩
  · exact Executes.outOfBounds _ _

/-- Locating an element of a variable that holds a list of scalars, whose
index evaluates to an `Int`, gives a part that holds a scalar of the
elements' type, or stops at an index out of bounds. Only the index can
overwrite a cell. -/
theorem elemRef {prog : Program} {env : Env} {m : Machine} {x : Name} {b : Binding} {i : Expr} {u : Ty}
    {es : List Value} {loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es)) (typed : ∀ w ∈ es, ScalarValue u w) (fuel : Nat)
    (index : ∀ n, n < fuel → Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ Overwrites env m.store store)) :
    Executes (placeRef prog fuel env (.index (.var x) i)) m
      (fun r store => ScalarPart store u r ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [placeRef]
    refine Executes.nested 1 ((readVariableRef lookup prog n m).bindExec ?_)
    refine (index n (Nat.lt_succ_self n)).bind ?_
    rintro v s ⟨int, grown⟩
    obtain ⟨k, rfl⟩ : ∃ k, v = .int k := by
      cases int.scalar (.inl rfl) with
      | int k => exact ⟨k, rfl⟩
    have now := grown.list slot
    simp only [asInt, pure_bind, root]
    refine (readListRoot now).bindExec ?_
    refine (positionRuns typed k s).bind ?_
    rintro j s' ⟨⟨w, at_, hw⟩, same⟩
    rw [← same] at now grown
    exact Executes.pure ⟨⟨.list es, w, now, by simp [Value.get, at_], hw⟩, grown⟩

end MojoGrimoire.Soundness
