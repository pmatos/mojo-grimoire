import MojoGrimoire.Soundness.ScalarAssignCheck
import MojoGrimoire.Soundness.ScalarPrintCheck
import MojoGrimoire.Soundness.ListDeclCheck
import MojoGrimoire.Soundness.ListLiteral

/-!
The scalar statement proof uses both an execution result and the checker's
assignment effects on enclosing variables. A declaration, of a scalar or
of a list variable, an assignment, a print or a pass obtains these facts
directly from the executable checker,
in either phase and whether or not the code is reachable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- The properties of a successfully checked scalar statement needed by
the next statement and by any enclosing branch or loop, in a body whose
result type is `res`. It runs where the checker validates ownership, and
finishes only if the state after it is reachable. Its writes matter only
then. -/
structure CheckedScalarStmt (prog : Program) (L : List Name) (res : Ty) (stmt : Stmt) (before after : Check.State) :
    Prop where
  run : Strict before → RunsStmt prog res before.vars after.vars after.live stmt
  writes : after.live = true → BlockChanges (fun x => scalarWrites x stmt) before.vars after.vars
  vars : ScalarVars L after.vars
  live : after.live = (before.live && falls stmt)
  phase : after.phase = before.phase
  quiet : after.allChecks = before.allChecks

/-- The checker state after a statement is in the same mode as before it. -/
theorem CheckedScalarStmt.mode {L : List Name} {prog res stmt before after}
    (checked : CheckedScalarStmt prog L res stmt before after) (mode : ScalarMode before) :
    ScalarMode after :=
  ⟨checked.phase ▸ mode.phase, checked.quiet ▸ mode.quiet⟩

/-- A statement that leaves the names in scope unchanged retains the
ownership and type layout of its enclosing scope. -/
theorem CheckedScalarStmt.ofScope {L : List Name} {prog res stmt s s'} (locals : ScalarVars L s.vars)
    (through : falls stmt = true)
    (run : Strict s → RunsStmt prog res s.vars s'.vars true stmt)
    (writes : ScalarChanges (fun x => scalarWrites x stmt) s.vars s'.vars)
    (live : s'.live = s.live) (phase : s'.phase = s.phase) (quiet : s'.allChecks = s.allChecks) :
    CheckedScalarStmt prog L res stmt s s' :=
  ⟨fun strict => by rw [live, strict.1]; exact run strict, fun _ => ⟨[], _, rfl, writes⟩,
    locals.ofLayout writes.layout, by rw [live, through, Bool.and_true], phase, quiet⟩

/-- A source declaration passes its fresh ordinary name and initial value
into the scalar frame used by the rest of the block. -/
theorem checkedDeclStmt {L : List Name} {prog sig res s s' x t init} (mode : ScalarMode s)
    (fragment : ListFunctions prog) (locals : ScalarVars L s.vars)
    (ordinary : isTempName x = false) (out : x ∉ L) (scalar : t = .int ∨ t = .bool)
    (free : ∀ e, init = some e → callsFree prog e = true) (expr : ∀ e, init = some e → scalarExpr e = true) (avoid : ∀ e, init = some e → avoids prog L e = true)
    (check : (checkSimple prog sig (.decl x t init)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L res (.decl x t init) s s' := by
  obtain ⟨fresh, typed, state⟩ :=
    checkedScalarDecl mode fragment locals.noTemps locals.access scalar free expr avoid check
  rw [state]
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _,
    locals.declare fresh ordinary out scalar, by simp [falls], rfl, rfl⟩
  change RunsStmt prog res s.vars _ s.live _
  rw [strict.1]
  exact RunsStmt.declare fresh (.inl scalar) fun e h _ _ _ calls frame =>
    (frame.eval calls ((typed e h).strict strict)).value.weaken fun _ _ ⟨value, grown⟩ =>
      ⟨.scalar (value.scalar scalar), grown⟩

/-- A source declaration of a list variable passes its fresh ordinary
name and its list into the frame used by the rest of the block. -/
theorem checkedListDeclStmt {L : List Name} {prog sig res s s' x u es} (mode : ScalarMode s)
    (fragment : ListFunctions prog) (locals : ScalarVars L s.vars)
    (ordinary : isTempName x = false) (named : x ∈ L) (elem : u = .int ∨ u = .bool)
    (free : ∀ e ∈ es, callsFree prog e = true) (scalar : ∀ e ∈ es, scalarExpr e = true)
    (avoid : ∀ e ∈ es, avoids prog L e = true)
    (check : (checkSimple prog sig (.decl x (.list u) (some (.list (.list u) es)))).run s = .ok ((),s')) :
    CheckedScalarStmt prog L res (.decl x (.list u) (some (.list (.list u) es))) s s' := by
  obtain ⟨fresh, typed, state⟩ :=
    checkedListDecl mode fragment locals.noTemps locals.access elem free scalar avoid check
  rw [state]
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _,
    locals.push fresh ordinary (.inr ⟨named, u, rfl, elem⟩), by simp [falls], rfl, rfl⟩
  change RunsStmt prog res s.vars _ s.live _
  rw [strict.1]
  refine RunsStmt.declare fresh (.inr ⟨u, rfl, elem⟩) ?_
  rintro _ ⟨⟩ _ _ _ calls frame
  exact evalListLiteral frame elem (fun e mem => (typed e mem).strict strict) calls

/-- Checking an assignment gives an update to exactly its scalar target. -/
theorem checkedAssignStmt {L : List Name} {prog sig res s s' x e} (mode : ScalarMode s)
    (fragment : ListFunctions prog) (locals : ScalarVars L s.vars)
    (free : callsFree prog e = true) (scalar : scalarExpr e = true) (avoid : avoids prog L e = true)
    (check : (checkSimple prog sig (.assign (.var x) e)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L res (.assign (.var x) e) s s' := by
  obtain ⟨run, writes, live, stay, quiet⟩ := checkedScalarAssign mode fragment locals free scalar avoid check
  exact .ofScope locals rfl run writes live stay quiet

/-- Checking a print supplies all argument types and preserves the input frame. -/
theorem checkedPrintStmt {L : List Name} {prog sig res s s' args} (mode : ScalarMode s)
    (fragment : ListFunctions prog) (locals : ScalarVars L s.vars)
    (free : ∀ e ∈ args, callsFree prog e = true) (scalar : ∀ e ∈ args, scalarExpr e = true) (avoid : ∀ e ∈ args, avoids prog L e = true)
    (check : (checkSimple prog sig (.print args)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L res (.print args) s s' := by
  obtain ⟨eq, typed⟩ :=
    checkedScalarPrint mode fragment locals.noTemps locals.access free scalar avoid s.changes () s' check
  rw [eq]
  refine .ofScope locals rfl (fun strict => RunsStmt.print fun e mem => ?_)
    (ScalarChanges.unchanged _) rfl rfl rfl
  obtain ⟨t, h, -⟩ := typed e mem
  exact ⟨t, h.strict strict⟩

/-- A pass leaves the checker and interpreter frames unchanged. -/
theorem checkedPassStmt {L : List Name} {prog sig res s s'} (locals : ScalarVars L s.vars)
    (check : (checkSimple prog sig .pass).run s = .ok ((),s')) : CheckedScalarStmt prog L res .pass s s' := by
  change Except.ok (ε := CheckError) ((), s) = .ok ((), s') at check
  cases check
  exact .ofScope locals rfl (fun _ => RunsStmt.pass prog _ _) (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
