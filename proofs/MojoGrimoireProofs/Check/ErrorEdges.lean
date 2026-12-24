import MojoGrimoireProofs.Check.StateReads

/-!
The edge by which an error leaves a statement. A call that may raise marks
the statement (`checkRaises`), and with no clause of a `try` around it, what
follows takes the mark off again (`leaveEdge`): it only requires that the
parameters passed `mut` are whole there.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup

/-- A check of the flow phase that reads the state reads it in any phase. -/
theorem flowCheck_readonly {check : CheckM Unit} (h : ReadOnly check) : ReadOnly (flowCheck check) := by
  unfold flowCheck flowCheckAt
  apply Preserves.get.bind
  intro s
  split
  · exact h
  · exact Preserves.pure _

/-- An accepted call that may raise marks its statement, and does nothing
else. -/
theorem checkRaises_ok {raises : Bool} {s out : State} {u : Unit}
    (ok : (checkRaises raises).run s = .ok (u, out)) : out = {s with raising := raises || s.raising} := by
  cases raises with
  | false => cases ok; rfl
  | true =>
    have run : (checkRaises true).run s =
        if s.raises then .ok ((), {s with raising := true}) else .error .raisingCall := by
      cases h : s.raises <;>
        simp [checkRaises, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, StateT.run, Except.bind,
          h, pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw,
          throwThe, MonadExceptOf.throw, StateT.lift]
    rw [run] at ok
    split at ok
    · cases ok; rfl
    · cases ok

/-- The check that no parameter passed `mut` has a part left uninitialized. -/
def wholeAtEdge (s : State) : CheckM Unit :=
  flowCheck do
    for v in s.vars.reverse do
      if v.access == .mutable then
        if let some u := v.uninit.head? then throw (.uninitializedUse (partPlace v.name u))

theorem wholeAtEdge_readonly (s : State) : ReadOnly (wholeAtEdge s) := by
  apply flowCheck_readonly
  refine (Preserves.loop _ _ _ fun v _ _ => ?_).bind fun _ => Preserves.pure _
  split
  · split
    · intro _ _ _ bad; cases bad
    · exact Preserves.pure _
  · exact Preserves.pure _

/-- The checks of an error that leaves the function: each variable that ends
there must be one that may be destroyed, and the parameters must be whole. -/
def endsAtEdge (prog : Program) (s : State) : CheckM Unit := do
  for v in s.vars.take (s.vars.length - 0) do
    checkAbandoned prog v
    if v.access == .constructing && !v.uninit.isEmpty && holdsMemory prog v then
      flowThrowAt .ends (CheckError.missingExplicitDestruction v.name)
  wholeAtEdge s

theorem endsAtEdge_readonly (prog : Program) (s : State) : ReadOnly (endsAtEdge prog s) := by
  have thrown (err : CheckError) : ReadOnly (flowThrowAt .ends err) := by
    unfold flowThrowAt flowCheckAt
    apply Preserves.get.bind
    intro s
    split <;> first | exact Preserves.pure _ | exact Preserves.throw _
  have abandoned (v : VarState) : ReadOnly (checkAbandoned prog v) := by
    unfold checkAbandoned requireDeinitable
    split
    · split <;> first | exact Preserves.pure _ | exact throw_readonly _ _
    · split <;> first | exact Preserves.pure _ | exact thrown _
  refine (Preserves.loop _ _ _ fun v _ _ => ?_).bind fun _ => wholeAtEdge_readonly s
  refine (abandoned v).bind fun _ => ?_
  split
  · exact (thrown _).bind fun _ => Preserves.pure _
  · exact Preserves.pure _

/-- With no clause of a `try` around it, leaving a statement by the edge of
its errors takes off the mark, and does nothing else. -/
theorem leaveEdge_ok {prog : Program} {s out : State} {u : Unit} (tries : s.tries = [])
    (ok : (leaveEdge prog).run s = .ok (u, out)) : out = {s with raising := false} := by
  cases marked : s.raising with
  | false =>
    have run : (leaveEdge prog).run s = .ok ((), s) := by
      show (if s.raising = true then _ else pure () : CheckM Unit).run s = _
      rw [marked]
      rfl
    rw [run] at ok
    cases ok
    rw [← marked]
  | true =>
    have run : (leaveEdge prog).run s =
        (if s.live then endsAtEdge prog s else pure () : CheckM Unit).run {s with raising := false} := by
      show (if s.raising = true then _ else pure () : CheckM Unit).run s = _
      rw [marked]
      show (if s.live = true then _ else pure () : CheckM Unit).run {s with raising := false} = _
      rw [tries]
      rfl
    rw [run] at ok
    split at ok
    · exact endsAtEdge_readonly prog s _ _ _ ok
    · cases ok; rfl

end MojoGrimoire.Check
