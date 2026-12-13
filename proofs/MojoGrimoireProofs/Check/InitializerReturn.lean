import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoire.Check.Block

/-!
A value return in an initializer assigns to the whole receiver before
leaving the body. The end test concerns the old receiver, so retain
its record through the value check and the recording of the write.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput

/-- A successful explicit copy reads the variable and leaves
the state reached by its initialization test. -/
theorem checkExprAs_copyVar {prog : Program} {s : State} {x : Name} {v : VarState}
    {last : State} {ty : Ty} {p : Option Place}
    (found : s.vars.find? (·.name == x) = some v)
    (out : ∀ os m o i, v.access ≠ .alias os m o i)
    (ok : (checkExprAs prog false (.copy (.var x)) false p).run s = .ok (ty, last)) :
    (requireInit v (.var x)).run s = .ok ((), last) := by
  rw [checkExprAs, checkIndices_var, pure_bind] at ok
  obtain ⟨_, mid, probe, rest⟩ := bind_success ok
  have same := probe_state _ _ _ _ _ _ probe
  subst mid
  obtain ⟨u, t, read, accepted⟩ := bind_success rest
  unfold requireCopyable at accepted
  split at accepted
  · split at accepted <;> cases accepted
  cases accepted
  rw [readPlace_eq, bind_value (placeTy_found found), splitPlace_var,
    bind_value (show (lookup x).run s = .ok (v, s) by rw [lookup_run, found])] at read
  split at read
  · exact absurd ‹v.access = _› (out _ _ _ _)
  · obtain ⟨⟨⟩, t, checked, done⟩ := bind_success read
    cases done
    exact checked

theorem copyVar_mode (prog : Program) (x : Name) :
    checkExprAs prog false (.copy (.var x)) false (some (.var "self")) =
      checkExpr prog (.copy (.var x)) := by
  rw [checkExpr_asValue, checkExprAs, checkExprAs]

/-- An accepted value return establishes the value property at the
receiver type. The original receiver passed the end test at the root,
and control cannot reach the statement following the return. -/
theorem checkStmt_initializerReturn {prog : Program} {fd : FunDecl} {v : VarState}
    {ps : List Param} {s last : State} {e : Expr} {P : Ty → Prop}
    (params : fd.params = ⟨.out, "self", v.ty⟩ :: ps)
    (result : fd.result = .noneType) (origin : fd.origin = none)
    (found : s.vars.find? (·.name == "self") = some v) (out : v.access = .constructing)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var "self")) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (value : ∀ mid, (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.var "self")) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      expect (← placeTy prog (.var "self")) t).run s = .ok ((), mid) →
        mid = {s with changes := mid.changes} ∧ P v.ty)
    (ok : (checkStmt prog fd (.ret (some e))).run s = .ok ((), last)) :
    last.live = false ∧ P v.ty ∧
      ∃ c t, (checkPartEnd prog v []).run {s with changes := c} = .ok ((), t) := by
  simp only [checkStmt, checkSimple, origin] at ok
  have outResult : fd.resultOut = none := by
    cases h : fd.resultOut with
    | none => rfl
    | some p =>
      simp only [h] at ok
      obtain ⟨_, _, _, rejected⟩ := bind_success ok
      exact nomatch rejected
  simp only [outResult, result, params] at ok
  change (do
    checkAssign prog (.var "self") e
    checkExit prog
    modify fun st : State => {st with live := false}).run s = .ok ((), last) at ok
  obtain ⟨⟨⟩, assigned, assign, rest⟩ := bind_success ok
  obtain ⟨⟨⟩, _, _, leave⟩ := bind_success rest
  refine ⟨by cases leave; rfl, ?_⟩
  obtain ⟨post, _, ended⟩ := checkAssign_initializerVar found (by simp [out]) origins mode
    noList wrong value assign
  exact ⟨post, ended⟩

end MojoGrimoire.Check
