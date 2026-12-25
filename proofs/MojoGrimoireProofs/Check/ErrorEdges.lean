import MojoGrimoireProofs.Check.EnvCases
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

/-- An accepted call that may raise marks its statement with the type of its
error, and does nothing else. -/
theorem checkRaises_ok {raises : Bool} {t : Ty} {s out : State} {u : Unit}
    (ok : (checkRaises raises t).run s = .ok (u, out)) :
    out = {s with raising := raises || s.raising, errorKind := if raises then t else s.errorKind} := by
  cases raises with
  | false => cases ok; rfl
  | true =>
    have run : (checkRaises true t).run s =
        if s.raises then .ok ((), {s with raising := true, errorKind := t}) else .error .raisingCall := by
      cases h : s.raises <;>
        simp [checkRaises, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, StateT.run, Except.bind,
          h, pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw,
          throwThe, MonadExceptOf.throw, StateT.lift]
    rw [run] at ok
    split at ok
    · cases ok; rfl
    · cases ok

/-- The state from which the edge of a condition `c` that is no test of an error is
checked: a literal condition can rule it out. -/
def State.taken (s : State) (c : Expr) (b : Bool) : State := {s with live := s.live && canTake c b}

/-- In a point that an error reaches, only the test of an error's type changes
more than whether the edge can be reached. -/
theorem State.taking_eq {s : State} {c : Expr} (reached : s.phantom = false) (plain : ∀ ts, c ≠ .call "$catch" ts) (b : Bool) :
    s.taking c b = s.taken c b := by
  unfold State.taking
  rw [ite_eq_right (by simp [reached])]
  split
  · exact absurd rfl (plain _)
  · rfl

/-- An accepted call of a function that names no type of errors may only mark its
statement, where an error can reach the statement. -/
theorem checkCallee_ok {prog : Program} {callee : Option FunDecl} {s out : State} {u : Unit}
    (kind : s.errorKind = builtinErrorType) (reached : s.phantom = false)
    (plain : ∀ fd, callee = some fd → namesNoError fd.raises = true)
    (ok : (checkCallee prog callee).run s = .ok (u, out)) : ∃ b, out = {s with raising := b} := by
  cases callee with
  | none => cases ok; exact ⟨s.raising, rfl⟩
  | some fd =>
    obtain ⟨_, s1, marked, ok⟩ := bind_success (act := checkRaises fd.raises (errorKind prog (raisedTy prog fd))) ok
    have same : s1 = {s with raising := fd.raises.any || s.raising} := by
      rw [checkRaises_ok marked]
      have named := plain fd rfl
      cases declared : fd.raises with
      | plain => simp [raisedTy, declared, errorKind, Raising.any, ← kind, show (Raising.plain == Raising.plain) = true from rfl]
      | error t =>
        rw [declared, namesNoError, beq_iff_eq] at named
        simp [Raising.any, named]
      | _ => simp [Raising.any]
    have quiet : s1.phantom = false := by rw [same]; exact reached
    refine ⟨_, Eq.trans ?_ same⟩
    obtain ⟨_, s2, read, ok⟩ := bind_success (act := get) ok
    cases read
    obtain ⟨_, s2, read, ok⟩ := bind_success (act := get) ok
    cases read
    simp only [quiet, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false] at ok
    cases ok
    rfl

/-- The check that no parameter passed `mut` has a part left uninitialized,
unless the error is one of a handler that no error reaches. -/
def wholeAtEdge (s : State) : CheckM Unit :=
  unless s.phantom do flowCheck do
    for v in s.vars.reverse do
      if v.access == .mutable then
        if let some u := v.uninit.head? then throw (.uninitializedUse (partPlace v.name u))

theorem wholeAtEdge_readonly (s : State) : ReadOnly (wholeAtEdge s) := by
  unfold wholeAtEdge
  split
  · exact Preserves.pure _
  apply flowCheck_readonly
  refine (Preserves.loop _ _ _ fun v _ _ => ?_).bind fun _ => Preserves.pure _
  split
  · split
    · intro _ _ _ bad; cases bad
    · exact Preserves.pure _
  · exact Preserves.pure _

/-- With no clause of a `try` around it, leaving a statement by the edge of
its errors takes off the mark, and does nothing else. -/
theorem leaveEdge_ok {s out : State} {u : Unit} (tries : s.tries = [])
    (ok : leaveEdge.run s = .ok (u, out)) : out = {s with raising := false} := by
  cases marked : s.raising with
  | false =>
    have run : leaveEdge.run s = .ok ((), s) := by
      show (if s.raising = true then _ else pure () : CheckM Unit).run s = _
      rw [marked]
      rfl
    rw [run] at ok
    cases ok
    rw [← marked]
  | true =>
    have run : leaveEdge.run s =
        (if s.live then wholeAtEdge s else pure () : CheckM Unit).run {s with raising := false} := by
      show (if s.raising = true then _ else pure () : CheckM Unit).run s = _
      rw [marked]
      show (if s.live = true then _ else pure () : CheckM Unit).run {s with raising := false} = _
      rw [tries]
      rfl
    rw [run] at ok
    split at ok
    · exact wholeAtEdge_readonly s _ _ _ ok
    · cases ok; rfl

end MojoGrimoire.Check
