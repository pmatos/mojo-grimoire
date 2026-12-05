import MojoGrimoire.Soundness.RunMain
import MojoGrimoire.Soundness.ScalarLogic
import MojoGrimoire.Soundness.ScalarArgs

/-!
A call of a function with scalar parameters evaluates its arguments in
order, reads them into values, binds each parameter to a new cell of its
own, runs the body of the function from those variables with less fuel,
and gives back what the body returns: a value of the function's result
type, or nothing when the call is a statement, which destroys the value.
The parameters' cells lie past every cell of the caller, so, when every
function is safe to call with less fuel, the call keeps every cell of the
store it starts from. The same call is a value, an operand and a result
of an expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Destroying `None` changes nothing. -/
theorem destroy_none (prog : Program) (fuel : Nat) (m : Machine) :
    Executes (destroy prog fuel .none) m (fun _ store => store = m.store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [destroy.eq_def]
    change Executes (nested 3 (pure ())) m _
    exact Executes.nested 3 (Executes.pure (a := ()) rfl)

/-- Destroying a value that a function returns changes nothing. -/
theorem destroy_returned {t : Ty} {r : Result} (typed : Returns t r) (prog : Program) (fuel : Nat)
    (m : Machine) : Executes (destroy prog fuel r.owned) m (fun _ store => store = m.store) := by
  obtain ⟨v, rfl, none | scalar⟩ := typed
  · rw [none.1]
    exact destroy_none prog fuel m
  · exact (destroyScalar scalar prog fuel m).executes.weaken fun _ _ h => h.2

/-- What a call to a function with scalar parameters makes for its
evaluated arguments: nothing, since each is passed by value. -/
theorem madeBy_scalar {store : Array Value} {params : List Param} {ps : List Pending}
    (length : ps.length = params.length)
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt store prm.ty p) (k : Nat) :
    madeBy k [] ps = [] := by
  have shape (p) (mem : p ∈ ps) :
      (∃ o, p = .copy o) ∨ (∃ o, p = .load o) ∨ ∃ v, p = .arg (.value v) := by
    obtain ⟨prm, hp⟩ := exists_zip_of_mem length mem
    exact (pending prm p hp).shape
  unfold madeBy
  simp only [List.getElem?_nil, Option.getD_none, List.map_nil, List.nil_append,
    List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  refine ⟨fun j _ => ?_, fun ⟨p, i⟩ mem => ?_⟩
  · cases hj : ps[j]? with
    | none => rfl
    | some p =>
      rcases shape p (List.mem_of_getElem? hj) with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨v, rfl⟩ <;> rfl
  · rcases shape p (List.fst_mem_of_mem_zipIdx mem) with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨v, rfl⟩ <;> rfl

/-- A call to a function with scalar parameters, of scalar arguments of
their types, extends the store, when every function is safe to call with
less fuel. It gives back a value of the function's result type, or
nothing when it is discarded, once it destroys that value. -/
theorem evalCall_returns {prog : Program} {vars f fd env m fuel} {args : List Expr} (discard : Bool)
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (evalCall prog fuel env (.call f args) [] [] [] discard) m (fun r store =>
      (discard = true → r = .value .none) ∧ (discard = false → Returns fd.result r) ∧
        Extends m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ j =>
    rw [evalCall]
    simp only [findStruct_nil callee.noStructs, callee.found, List.isEmpty_nil, ite_true, List.filter_nil]
    apply Executes.nested 1
    apply (evalArgs_scalar callee.noStructs fd.params args [] j m callee.params argsRun.arity
      argsRun.scalar argsRun.runs (calls.mono (Nat.le_succ j)) frame).bind
    rintro _ s0 ⟨ps, rfl, len, pending, e0⟩
    apply (loadArgs_scalar callee.params len pending).bind
    rintro as s1 ⟨same, lenAs, typedAs⟩
    have made := madeBy_scalar len pending 0
    apply (dropEmptyRead prog j env s1).bindExec
    have start : Extends m.store s1.store := same ▸ e0
    apply Executes.bind (q := fun r store => Returns fd.result r ∧ Extends m.store store)
    · apply callFun_of_body (bound := fun env' store => ParamCells fd.params store env' ∧
          Extends s1.store store ∧ ∀ b ∈ env', s1.store.size ≤ b.2.ref.loc)
        (returned := fun r store => Returns fd.result r ∧ Extends m.store store) j
      · exact bindParams_scalar s1 lenAs typedAs
      · rintro n env' s eq ⟨cells, bound, above⟩
        exact (calls fd callee.mem n (by omega) s env' cells).weaken fun _ _ ⟨r, confined⟩ =>
          ⟨r, start.trans (confined.extends_below bound above)⟩
      · rintro n r s3 - ⟨typed, e3⟩
        apply (dropEmptyRead prog j env s3).bindExec
        simp only [made, dropMade, List.reverse_nil, pure_bind]
        cases discard
        · exact Executes.pure ⟨typed, e3⟩
        · apply (destroy_returned typed prog j s3).bind
          intro _ s5 e5
          exact Executes.pure ⟨typed, by rw [e5]; exact e3⟩
    · rintro r s3 ⟨typed, e3⟩
      apply (dropEmptyRead prog j env s3).bindExec
      obtain ⟨v, rfl, hv⟩ := typed
      cases discard
      · exact Executes.pure ⟨nofun, fun _ => ⟨v, rfl, hv⟩, e3⟩
      · exact Executes.pure ⟨fun _ => rfl, nofun, e3⟩

/-- A call gives back a value of its function's result type and extends
the store. -/
theorem evalResult_call {prog : Program} {vars f fd env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    Executes (evalResult prog fuel env (.call f args)) m
      (fun r store => Returns fd.result r ∧ Extends m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    rw [evalResult]
    exact ((evalCall_returns false callee argsRun (calls.mono (Nat.le_succ n)) frame).weaken
      fun _ _ ⟨_, typed, grown⟩ => ⟨typed rfl, grown⟩).nested 1

/-- The value, operand and result of a call: a value of its function's
result type, in a store that extends the one it starts from. -/
theorem ScalarEvaluation.call {prog : Program} {vars f fd env m fuel} {args : List Expr}
    (callee : ScalarCallee prog f fd) (argsRun : ArgsRun prog vars env fd args)
    (calls : SafeCalls prog fuel) (frame : ScalarFrame m.store vars env) :
    ScalarEvaluation prog fuel env m (.call f args) fd.result := by
  refine ⟨?_, ?_, evalResult_call callee argsRun calls frame⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      change Executes (nested 1 (do (← evalResult prog n env (.call f args)).read)) m _
      apply Executes.nested 1
      apply (evalResult_call callee argsRun (calls.mono (Nat.le_succ n)) frame).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨typed, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      have late : Interp.lateCall prog (.call f args) = none := lateCall_nil callee.noStructs _
      unfold evalOperand
      dsimp only
      rw [late]
      apply Executes.nested 1
      apply (evalResult_call callee argsRun (calls.mono (Nat.le_succ n)) frame).bind
      rintro _ s ⟨⟨v, rfl, typed⟩, grown⟩
      exact Executes.pure ⟨.val typed, grown⟩

end MojoGrimoire.Soundness
