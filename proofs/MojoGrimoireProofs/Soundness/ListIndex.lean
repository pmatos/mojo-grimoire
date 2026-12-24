import MojoGrimoireProofs.Soundness.ListLen
import MojoGrimoireProofs.Soundness.StructRead

/-!
Locating an element `xs[i]` of a list variable that is no reference. The run locates the
variable, evaluates the index, and only then reads the list in the
variable's cell and compares the index with its length. An index out of
bounds ends the run with an error that soundness permits. The index may
call functions, which overwrite only scalars, so the list is still the one
that the variable held before. So the element is a scalar operand, which a
later operand leaves at its type (`elemRuns`).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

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

/-- One step of locating an element of a variable that holds a list of
scalars, whose index evaluates to an `Int`, gives a part that holds a scalar
of the elements' type: the cell holds a value whose part at the reference's
path is such a scalar. It may run out of fuel or stack, or stop at an index
out of bounds. Only the index can overwrite a cell. -/
theorem elemPart {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {x : Name} {b : Binding} {i : Expr} {u : Ty}
    {es : Storage Value} {cap loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es cap)) (typed : ∀ w ∈ es.toList, ScalarValue u w) (n : Nat)
    (index : Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ OverwritesAt fields env m.store store)) :
    Executes (placePart prog env (placeResult prog n env) (evalExpr prog n env) (evalResult prog n env) (.index (.var x) i)) m
      (fun o store => ∃ r, o = .ref r ∧ (∃ c w, store[r.loc]? = some c ∧ c.part r.path = some w ∧ ScalarValue u w) ∧
        OverwritesAt fields env m.store store) := by
  simp only [placePart]
  refine (variableResult lookup prog n m).bindExec ?_
  refine index.bind ?_
  rintro v s ⟨int, grown⟩
  have now := grown.list slot
  have at_ (k : Int) : Executes (indexedRef (.ref ⟨loc, []⟩) k) s
      (fun o store => ∃ r, o = .ref r ∧ (∃ c w, store[r.loc]? = some c ∧ c.part r.path = some w ∧ ScalarValue u w) ∧
        OverwritesAt fields env m.store store) := by
    unfold indexedRef
    simp only [Result.read]
    refine (readListRoot now).bindExec ?_
    refine (positionRuns es.length k s).bind ?_
    rintro j s' ⟨lt, same⟩
    rw [← same] at now grown
    have elem : es[j]? = some (es.elem j) := by rw [getElem?_pos es j lt]; rfl
    exact Executes.pure ⟨_, rfl, ⟨.list es cap, es.elem j, now, by simp [Value.part, elem], typed _ (mem_of_getElem? elem)⟩, grown⟩
  obtain ⟨k, hk⟩ := (int.scalar (.inl rfl)).int_cases
  rcases hk with rfl | rfl
  · simp only [asInt, pure_bind, root]
    exact at_ k
  · simp only [asInt, pure_bind, root]
    exact at_ (wrap k)

/-- An element of a list of scalars is located in its variable's cell
(`elemPart`), at every fuel. -/
theorem elemResult {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {x : Name} {b : Binding} {i : Expr} {u : Ty}
    {es : Storage Value} {cap loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es cap)) (typed : ∀ w ∈ es.toList, ScalarValue u w) (fuel : Nat)
    (index : ∀ n, n < fuel → Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ OverwritesAt fields env m.store store)) :
    Executes (placeResult prog fuel env (.index (.var x) i)) m
      (fun o store => ∃ r, o = .ref r ∧ (∃ c w, store[r.loc]? = some c ∧ c.part r.path = some w ∧ ScalarValue u w) ∧
        OverwritesAt fields env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [placeResult]
    exact Executes.nested 1 (elemPart lookup root slot typed n (index n (Nat.lt_succ_self n)))

/-- The reference to an element of a list of scalars names a scalar of the
elements' type (`elemPart`). -/
theorem elemRef {fields : List Ref} {prog : Program} {env : Env} {m : Machine} {x : Name} {b : Binding} {i : Expr} {u : Ty}
    {es : Storage Value} {cap loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es cap)) (typed : ∀ w ∈ es.toList, ScalarValue u w) (fuel : Nat)
    (index : ∀ n, n < fuel → Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ OverwritesAt fields env m.store store)) :
    Executes (placeRef prog fuel env (.index (.var x) i)) m
      (fun r store => (∃ c w, store[r.loc]? = some c ∧ c.part r.path = some w ∧ ScalarValue u w) ∧
        OverwritesAt fields env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [placeRef]
    refine Executes.nested 1 ((elemPart lookup root slot typed n (index n (Nat.lt_succ_self n))).bind ?_)
    rintro _ s ⟨r, rfl, held⟩
    exact Executes.pure held

/-- An element yields the scalar in its list cell. An operand locates
that element before later reads, and an index may call scalar functions. -/
theorem elemRuns {prog : Program} {ctx : EvalContext prog} {env : Env} {vars : List VarState}
    {x : Name} {v : VarState} {u : Ty} {i : Expr}
    (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access) (list : v.ty = .list u)
    (init : initialized v.uninit [] = true) (index : ScalarRunsAt prog ctx vars env i .int) :
    ScalarRunsAt prog ctx vars env (.place (.index (.var x) i)) u := by
  intro building fuel m calls frame
  obtain ⟨loc, es, cap, ⟨_, lookup⟩, slot, -, typed⟩ := frame.lookupList found access list init
  have ref (k) (le : k ≤ fuel) := elemResult lookup (show (varBinding loc v _).ref = ⟨loc, []⟩ from rfl) slot typed k
    (fun n lt => (index n m (ctx.mono calls (by omega)) frame).value)
  have eval (k) (le : k ≤ fuel) : Executes (evalExpr prog k env (.place (.index (.var x) i))) m
      (fun w store => ValueOf u w ∧ OverwritesAt ctx.fields env m.store store) := by
    cases k with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalExpr_place]
      refine Executes.nested 1 ((ref k (by omega)).bind ?_)
      rintro _ state ⟨r, rfl, ⟨c, w, slot, part, typed⟩, grown⟩
      exact ((readPart slot part typed).bind (copiedScalar typed prog k _ state)).executes.weaken
        fun _ _ ⟨eq, same⟩ => ⟨eq ▸ typed.valueOf, same ▸ grown⟩
  refine ⟨eval fuel (Nat.le_refl _), ?_, ?_⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalOperand_place]
      refine Executes.nested 1 ((ref k (Nat.le_succ _)).bind ?_)
      rintro _ _ ⟨r, rfl, ⟨c, w, slot, part, typed⟩, grown⟩
      exact Executes.pure ⟨.loc slot part typed, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ k =>
      rw [evalResult_place]
      refine Executes.nested 1 ?_
      exact (eval k (Nat.le_succ _)).bind fun w _ ⟨typed, grown⟩ => Executes.pure ⟨⟨w, rfl, typed⟩, grown⟩

end MojoGrimoire.Soundness
