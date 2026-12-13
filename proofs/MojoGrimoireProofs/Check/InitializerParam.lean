import MojoGrimoireProofs.Check.InitializerAssign

/-!
A whole assignment to a mutable parameter that still has its entry
record leaves the same record in place. In particular, the assignment
cannot affect a receiver under construction in the same frame.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core TypeCleanup CallInput

/-- A mutable parameter starts with mutable access. -/
theorem paramState_mutable {p : Param} (mutableParam : p.conv = .mutable) :
    (paramState p).access = .mutable := by simp [paramState, mutableParam]

/-- Assigning a whole value to an initialized mutable parameter records
the change and restores the parameter's exact state. The value check
may itself record changes. -/
theorem checkSimple_mutableParam {prog : Program} {fd : FunDecl} {s s' : State}
    {p : Param} {e : Expr} {P : Prop}
    (found : s.vars.find? (·.name == p.name) = some (paramState p)) (mutableParam : p.conv = .mutable)
    (origins : RefFacts.VarOrigins s.vars)
    (mode : checkExprAs prog false e false (some (.var p.name)) = checkExpr prog e)
    (noList : listUnknown e = false) (wrong : wrongIntLiteral e = none)
    (value : ∀ mid, (typedFirst (valueOwn prog e) <| copyLast do
      let t ← tryCatch (checkExpr prog e) fun err => do
        if err matches .implicitCopy _ && e matches .call .. | .method .. then
          expect (← placeTy prog (.var p.name)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
        throw err
      expect (← placeTy prog (.var p.name)) t).run s = .ok ((), mid) →
        mid = {s with changes := mid.changes} ∧ P)
    (ok : (checkSimple prog fd (.assign (.var p.name) e)).run s = .ok ((), s')) :
    P ∧ s' = {s with vars := setVar.go (paramState p) s.vars, changes := s'.changes} := by
  change (checkAssign prog (.var p.name) e).run s = _ at ok
  have access := paramState_mutable mutableParam
  obtain ⟨post, updated, _⟩ := checkAssign_initializerVar found (by simp [access]) origins mode
    noList wrong value ok
  have same : receiverAssigned prog (paramState p) [] = paramState p := by
    simp only [paramState, mutableParam]
    rfl
  rw [same] at updated
  exact ⟨post, updated⟩

end MojoGrimoire.Check
