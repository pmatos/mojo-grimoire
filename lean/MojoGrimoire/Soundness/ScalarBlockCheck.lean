import MojoGrimoire.Core.Source
import MojoGrimoire.Soundness.ScalarScopeCheck
import MojoGrimoire.Soundness.ScalarWhileCheck
import MojoGrimoire.Soundness.ScalarCallCheck

/-!
Checking and running a scalar source block proceed statement by statement.
Each nested scope removes its own declarations and retains assignments to
the enclosing cells. The induction follows the source syntax, including
both branches, the body that may run repeatedly in a while loop, and
calls to the functions of a program of scalar functions.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- The properties of an ordered sequence before it removes its own locals. -/
structure CheckedScalarBlock (prog : Program) (body : List Stmt) (before after : Check.State) : Prop where
  run : RunsBlock prog before.vars after.vars body
  writes : BlockChanges (fun x => scalarWritesBlock x body) before.vars after.vars
  vars : ScalarVars after.vars
  live : after.live = before.live
  phase : after.phase = before.phase

/-- Successful checking of both branches joins their scalar effects and frames. -/
theorem checkedBranchStmt {prog sig s s' c yes no} (phase : s.phase = .flow) (live : s.live = true)
    (locals : ScalarVars s.vars) (cond : scalarExpr c = true)
    (thenStep : ∀ a b : Check.State, a.phase = .flow → a.live = true → ScalarVars a.vars →
      (checkScope prog sig yes).run a = .ok ((),b) → CheckedScalarScope prog yes a b)
    (elseStep : ∀ a b : Check.State, a.phase = .flow → a.live = true → ScalarVars a.vars →
      (checkScope prog sig no).run a = .ok ((),b) → CheckedScalarScope prog no a b)
    (ok : (checkStmt prog sig (.ifElse c yes no)).run s = .ok ((),s')) :
    CheckedScalarStmt prog (.ifElse c yes no) s s' := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t,t) := rfl
  rw [checkStmt] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨same, typed⟩ := checkedScalarCond phase live locals.noTemps locals.owned cond () s0 condition
  subst s0
  rw [bindOk _ (get s)] at rest
  obtain ⟨⟨⟩,left,hy,rest⟩ := bind_ok rest
  have one := thenStep s left phase live locals hy
  let start := {s with events := left.events}
  have restore : (restoreKeeping s).run left = .ok ((),start) := rfl
  rw [bindOk _ (get left), bindOk _ restore] at rest
  obtain ⟨⟨⟩,right,hn,rest⟩ := bind_ok rest
  have two := elseStep start right phase live locals hn
  have liveL := one.live.trans live
  have liveR := two.live.trans live
  rw [bindOk _ (get right)] at rest
  change Except.ok (ε := CheckError) ((), {joinStates left right with events := right.events}) = _ at rest
  cases rest
  unfold joinStates
  simp only [liveL, liveR, Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨run, writes⟩ := scalarBranchEffects typed one.run two.run one.writes two.writes
  exact .ofScope locals run writes live.symm one.phase

mutual
/-- Every checked scalar source statement runs in its frame at every budget
at which every function is safe to call with less fuel. -/
theorem checkedStmtRun (stmt : Stmt) {prog sig s s'} (fragment : ScalarFunctions prog)
    (phase : s.phase = .flow) (live : s.live = true)
    (locals : ScalarVars s.vars) (scalar : scalarStmt stmt = true) (source : stmt.IsSource)
    (ok : (checkStmt prog sig stmt).run s = .ok ((),s')) : CheckedScalarStmt prog stmt s s' := by
  match stmt with
  | .pass =>
    simp only [checkStmt] at ok
    exact checkedPassStmt locals ok
  | .decl x t init =>
    simp only [checkStmt] at ok
    obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp scalar
    have ht : t = .int ∨ t = .bool := by simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty
    exact checkedDeclStmt phase live locals source.decl_name ht (fun e eq => by simpa [eq] using expr) ok
  | .assign (.var x) e =>
    simp only [checkStmt] at ok
    exact checkedAssignStmt phase live locals scalar ok
  | .print args =>
    simp only [checkStmt] at ok
    exact checkedPrintStmt phase live locals (List.all_eq_true.mp scalar) ok
  | .ifElse c yes no =>
    obtain ⟨cy, hn⟩ := Bool.and_eq_true_iff.mp scalar
    obtain ⟨hc, hy⟩ := Bool.and_eq_true_iff.mp cy
    obtain ⟨scy, sn⟩ := Bool.and_eq_true_iff.mp source
    obtain ⟨_, sy⟩ := Bool.and_eq_true_iff.mp scy
    exact checkedBranchStmt phase live locals hc
      (fun a b ph lv vs => checkedScopeRun yes (s := a) (s' := b) fragment ph lv vs hy sy)
      (fun a b ph lv vs => checkedScopeRun no (s := a) (s' := b) fragment ph lv vs hn sn) ok
  | .whileLoop c body =>
    obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp scalar
    obtain ⟨_, sb⟩ := Bool.and_eq_true_iff.mp source
    exact checkedWhileStmt phase live locals hc
      (fun a b ph lv vs => checkedScopeRun body (s := a) (s' := b) fragment ph lv vs hb sb) ok
  | .expr e =>
    obtain ⟨f, rfl⟩ := scalarStmt_expr scalar
    simp only [checkStmt] at ok
    exact checkedCallStmt phase locals fragment ok
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .ret _ | .drop _ | .dropIfPresent _ => contradiction
termination_by (sizeOf stmt, 0)

/-- Each checked statement supplies the frame and checker information for the tail. -/
theorem checkedBlockRun (body : List Stmt) {prog sig s s'} (fragment : ScalarFunctions prog)
    (phase : s.phase = .flow) (live : s.live = true)
    (locals : ScalarVars s.vars) (scalar : scalarBlock body = true) (source : sourceBlock body = true)
    (ok : (checkBlock prog sig body).run s = .ok ((),s')) : CheckedScalarBlock prog body s s' := by
  match body with
  | [] =>
    rw [checkBlock] at ok
    change Except.ok (ε := CheckError) ((),s) = _ at ok
    cases ok
    exact ⟨RunsBlock.nil _ _, BlockChanges.unchanged _, locals, rfl, rfl⟩
  | stmt :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp scalar
    obtain ⟨ss, sr⟩ := Bool.and_eq_true_iff.mp source
    let start := {s with changes := []}
    have clear : (modify (fun st : Check.State => {st with changes := []}) : CheckM Unit).run s = .ok ((),start) := rfl
    rw [checkBlock, bindOk _ clear] at ok
    obtain ⟨⟨⟩,mid,one,tail⟩ := bind_ok ok
    have first := checkedStmtRun stmt (s := start) fragment phase live locals hs ss one
    have last := checkedBlockRun rest (s := mid) fragment (first.phase.trans phase)
      (first.live.trans live) first.vars hr sr tail
    exact ⟨RunsBlock.cons first.run last.run, first.writes.then_ last.writes, last.vars,
      last.live.trans first.live, last.phase.trans first.phase⟩
termination_by (sizeOf body, 1)

/-- Leaving a nested block restores the enclosing scope while retaining outer assignments. -/
theorem checkedScopeRun (body : List Stmt) {prog sig s s'} (fragment : ScalarFunctions prog)
    (phase : s.phase = .flow) (live : s.live = true)
    (locals : ScalarVars s.vars) (scalar : scalarBlock body = true) (source : sourceBlock body = true)
    (ok : (checkScope prog sig body).run s = .ok ((),s')) : CheckedScalarScope prog body s s' := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  rw [checkScope, bindOk _ get] at ok
  obtain ⟨⟨⟩,mid,inside,exit⟩ := bind_ok ok
  have block := checkedBlockRun body fragment phase live locals scalar source inside
  obtain ⟨vars, live', phase'⟩ := checkedScopeExit s.vars.length exit
  refine ⟨?_, ?_, ?_, live'.trans block.live, phase'.trans block.phase⟩
  · rw [vars]; exact block.run.scoped (.refl _)
  · rw [vars]; exact block.writes.outer
  · rw [vars]; exact block.vars.drop _
termination_by (sizeOf body, 2)
end

end MojoGrimoire.Soundness
