import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoGrimoire.Soundness.ScalarPrintCheck

/-!
The scalar statement proof uses both an execution result and the checker's
assignment effects on enclosing variables. A declaration, assignment,
print or pass obtains these facts directly from the executable checker.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The properties of a successfully checked scalar statement needed by
the next statement and by any enclosing branch or loop. -/
structure CheckedScalarStmt (prog : Program) (stmt : Stmt) (before after : Check.State) : Prop where
  run : RunsStmt prog before.vars after.vars stmt
  writes : BlockChanges (fun x => scalarWrites x stmt) before.vars after.vars
  vars : ScalarVars after.vars
  live : after.live = before.live
  phase : after.phase = before.phase

/-- A statement that leaves the names in scope unchanged retains the
ownership and type layout of its enclosing scope. -/
theorem CheckedScalarStmt.ofScope {prog stmt s s'} (locals : ScalarVars s.vars)
    (run : RunsStmt prog s.vars s'.vars stmt)
    (writes : ScalarChanges (fun x => scalarWrites x stmt) s.vars s'.vars)
    (live : s'.live = s.live) (phase : s'.phase = s.phase) : CheckedScalarStmt prog stmt s s' :=
  ⟨run, ⟨[], _, rfl, writes⟩, locals.ofLayout writes.layout, live, phase⟩

/-- A source declaration passes its fresh ordinary name and initial value
into the scalar frame used by the rest of the block. -/
theorem checkedDeclStmt {prog sig s s' x t init} (phase : s.phase = .flow) (reachable : s.live = true) (locals : ScalarVars s.vars)
    (ordinary : isTempName x = false) (scalar : t = .int ∨ t = .bool)
    (expr : ∀ e, init = some e → scalarExpr e = true)
    (check : (checkSimple prog sig (.decl x t init)).run s = .ok ((),s')) :
    CheckedScalarStmt prog (.decl x t init) s s' := by
  obtain ⟨fresh, typed, state⟩ := checkedScalarDecl phase reachable locals.noTemps locals.owned scalar expr check
  subst s'
  exact ⟨RunsStmt.declare fresh scalar typed, BlockChanges.declare _ _,
    locals.declare fresh ordinary scalar, rfl, rfl⟩

/-- Checking an assignment gives an update to exactly its scalar target. -/
theorem checkedAssignStmt {prog sig s s' x e} (phase : s.phase = .flow) (reachable : s.live = true) (locals : ScalarVars s.vars)
    (scalar : scalarExpr e = true) (check : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((),s')) :
    CheckedScalarStmt prog (.assign (.var x) e) s s' := by
  obtain ⟨run, writes, live, stay⟩ := checkedScalarAssign phase reachable locals scalar check
  exact .ofScope locals run writes live stay

/-- Checking a print supplies all argument types and preserves the input frame. -/
theorem checkedPrintStmt {prog sig s s' args} (phase : s.phase = .flow) (reachable : s.live = true) (locals : ScalarVars s.vars)
    (scalar : ∀ e ∈ args, scalarExpr e = true) (check : (checkSimple prog sig (.print args)).run s = .ok ((),s')) :
    CheckedScalarStmt prog (.print args) s s' := by
  obtain ⟨eq, typed⟩ := checkedScalarPrint phase reachable locals.noTemps locals.owned scalar () s' check
  subst s'
  exact .ofScope locals (RunsStmt.print typed) (ScalarChanges.unchanged _) rfl rfl

/-- A pass leaves the checker and interpreter frames unchanged. -/
theorem checkedPassStmt {prog sig s s'} (locals : ScalarVars s.vars)
    (check : (checkSimple prog sig .pass).run s = .ok ((),s')) : CheckedScalarStmt prog .pass s s' := by
  change Except.ok (ε := CheckError) ((), s) = .ok ((), s') at check
  cases check
  exact .ofScope locals (RunsStmt.pass prog _) (ScalarChanges.unchanged _) rfl rfl

end MojoGrimoire.Soundness
