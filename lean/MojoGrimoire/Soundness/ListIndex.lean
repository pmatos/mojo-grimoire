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

/-- The position that an index names in a list of length `n` is below `n`.
Checking it changes nothing, and may stop at an index out of bounds. -/
theorem positionRuns (n : Nat) (k : Int) (m : Machine) :
    Executes (position n k) m (fun j store => j < n ∧ store = m.store) := by
  unfold position
  split
  · rename_i inside
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    exact Executes.pure ⟨by omega, rfl⟩
  · exact Executes.outOfBounds _ _

/-- Locating an element of a variable that holds a list of scalars, whose
index evaluates to an `Int`, gives a part that holds a scalar of the
elements' type: the cell holds a value whose part at the reference's path
is such a scalar. It may run out of fuel or stack, or stop at an index out of
bounds. Only the index can
overwrite a cell. -/
theorem elemRef {prog : Program} {env : Env} {m : Machine} {x : Name} {b : Binding} {i : Expr} {u : Ty}
    {es : List Value} {loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es)) (typed : ∀ w ∈ es, ScalarValue u w) (fuel : Nat)
    (index : ∀ n, n < fuel → Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ Overwrites env m.store store)) :
    Executes (placeRef prog fuel env (.index (.var x) i)) m
      (fun r store => (∃ c w, store[r.loc]? = some c ∧ c.get r.path = some w ∧ ScalarValue u w) ∧
        Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [placeRef]
    refine Executes.nested 1 ((readVariableRef lookup prog n m).bindExec ?_)
    refine (index n (Nat.lt_succ_self n)).bind ?_
    rintro v s ⟨int, grown⟩
    obtain ⟨k, hk⟩ := (int.scalar (.inl rfl)).int_cases
    rcases hk with rfl | rfl
    · have now := grown.list slot
      simp only [asInt, pure_bind, root]
      refine (readListRoot now).bindExec ?_
      refine (positionRuns es.length k s).bind ?_
      rintro j s' ⟨lt, same⟩
      rw [← same] at now grown
      exact Executes.pure ⟨⟨.list es, es[j], now, by simp [Value.get, lt], typed _ (List.getElem_mem lt)⟩, grown⟩
    · have now := grown.list slot
      simp only [asInt, pure_bind, root]
      refine (readListRoot now).bindExec ?_
      refine (positionRuns es.length (wrap k) s).bind ?_
      rintro j s' ⟨lt, same⟩
      rw [← same] at now grown
      exact Executes.pure ⟨⟨.list es, es[j], now, by simp [Value.get, lt], typed _ (List.getElem_mem lt)⟩, grown⟩

end MojoGrimoire.Soundness
