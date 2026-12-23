import MojoGrimoireProofs.Check.ElaborationCallState
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted
import MojoGrimoireProofs.Check.ElaborationReceiverBodies

/-!
The initializer selected for a struct occurs in the flow phase, including
when the recorded declaration order is incomplete. Its shape rules out
a missing result, so a reachable end with no loop exit outside a loop
must have passed the exit tests.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core ReceiverPreservation

/-- At a construction the caller supplies the parameters after `out self`
and receives a value of the struct type. -/
theorem callSig_initializer {prog : Program} {name : Name} {sd : StructDecl} {fd : FunDecl} {ps : List Param}
    (found : Check.Declares prog name sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps) :
    callSig prog name = .ok ⟨none, ps, .struct name, none, false⟩ := by
  simp only [callSig, found, init, signature]
  rfl

/-- A successful flow pass of an initializer includes its signature,
the block from its parameter state and, on ordinary fallthrough, the
exit tests. -/
theorem checkInit_block {prog : Program} {s : Name} {fd : FunDecl} {r : BodyResult}
    (ok : checkInit prog false .flow .ends s fd = .ok r) :
    checkSignature prog fd = .ok () ∧
    fd.result = .noneType ∧ fd.origin = none ∧
    ∃ st, (checkBlock prog fd fd.body).run
        (PassBodyPreservation.initial fd false .flow .ends false (resolvedInOrder prog)) = .ok ((), st) ∧
      (st.live = true → exitOutside fd.body = none →
        ∃ last, (checkExit prog).run st = .ok ((), last)) := by
  unfold checkInit at ok
  obtain ⟨u, shape, body⟩ := bind_ok _ _ ok
  obtain ⟨result, origin⟩ := init_shape_result s fd u shape
  rw [checkBody_run] at body
  obtain ⟨_, signature, body⟩ := bind_ok _ _ body
  obtain ⟨_, _, body⟩ := bind_ok _ _ body
  obtain ⟨_, run, _⟩ := bind_ok _ _ body
  simp only [bodyRun, StateT.run_bind] at run
  obtain ⟨⟨_, st⟩, block, run⟩ := bind_ok _ _ run
  refine ⟨signature, result, origin, st, block, ?_⟩
  intro live quiet
  have noResult : (fd.result != Ty.noneType || fd.origin.isSome) = false := by simp [result, origin]
  simp only [quiet, StateT.run_get, pure_bind, live, Bool.not_true, noResult, Bool.false_eq_true,
    ite_false, StateT.run_bind] at run
  obtain ⟨⟨_, last⟩, exit, _⟩ := bind_ok _ _ run
  exact ⟨last, exit⟩

/-- An initializer retains the declared type of its `out self`. -/
theorem bodyStates_initializer {fd : FunDecl} (named : fd.name = "__init__") :
    bodyStates fd = fd.params.reverse.map paramState := by
  simp [bodyStates, named]

/-- The state after the first statement is the entry to the remaining block. -/
theorem checkBlock_step {prog : Program} {fd : FunDecl} {stmt : Stmt}
    {body : List Stmt} {s last : State}
    (ok : (checkBlock prog fd (stmt :: body)).run s = .ok ((), last)) :
    ∃ mid, (checkStmt prog fd stmt).run {s with changes := []} = .ok ((), mid) ∧
      (checkBlock prog fd body).run mid = .ok ((), last) := by
  rw [checkBlock_cons, StateT.run_bind, StateT.run_modify, pure_bind] at ok
  obtain ⟨⟨⟩, mid, step, rest⟩ := CallInput.bind_success ok
  exact ⟨mid, step, rest⟩

/-- At the head of a block a field assignment starts with an empty
change history, then passes its final state to the rest of the block. -/
theorem checkBlock_assignment {prog : Program} {fd : FunDecl} {p : Place} {e : Expr}
    {body : List Stmt} {s last : State}
    (ok : (checkBlock prog fd (.assign p e :: body)).run s = .ok ((), last)) :
    ∃ mid, (checkSimple prog fd (.assign p e)).run {s with changes := []} = .ok ((), mid) ∧
      (checkBlock prog fd body).run mid = .ok ((), last) := by
  obtain ⟨mid, step, rest⟩ := checkBlock_step ok
  simp only [checkStmt] at step
  exact ⟨mid, step, rest⟩

/-- Assignments introduce no loop exits. -/
theorem exitOutside_assignment (p : Place) (e : Expr) (body : List Stmt) :
    exitOutside (.assign p e :: body) = exitOutside body := by
  simp [exitOutside, blockExitOutside, stmtExitOutside]

/-- A reachable initializer exit in the flow phase checks its bindings. -/
theorem initializerExitActive {s : State} (live : s.live = true) (flow : s.phase = .flow) :
    ReceiverPreservation.ExitActive s = true := by
  rw [ReceiverPreservation.ExitActive, live, flow]
  rfl

/-- No parameter is a local reference binding, whatever its convention. -/
theorem paramState_notAlias (p : Param) (os : List Place) (ss : List Shape) (mu : Bool) (temp : Bool) :
    (paramState p).access ≠ .alias os ss mu temp := by
  cases conv : p.conv <;> simp [paramState, conv]

end MojoGrimoire.Check
