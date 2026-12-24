import MojoGrimoireProofs.Soundness.ListAssign
import MojoGrimoireProofs.Soundness.ListElementWriteCheck
import MojoGrimoire.Core.Source
import MojoGrimoireProofs.Soundness.ScalarScopeCheck
import MojoGrimoireProofs.Soundness.ScalarWhileCheck
import MojoGrimoireProofs.Soundness.ScalarCallCheck
import MojoGrimoireProofs.Soundness.ScalarReturnCheck
import MojoGrimoireProofs.Soundness.RefDeclCheck
import MojoGrimoireProofs.Soundness.RefWrite
import MojoGrimoireProofs.Soundness.ScalarDiscardDecl
import MojoGrimoireProofs.Soundness.StatementRefs

/-!
The checker's state after the two branches of an `if` are joined, when
both are live, and when one of them never ends. The checks of blocks in
`Soundness/ScalarBlockCheck.lean` use it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- The properties of an ordered sequence before it removes its own locals. -/
structure CheckedScalarBlock (prog : Program) (L R : List Name) (P : List (Name × Ty)) (res : Ty) (body : List Stmt) (before after : Check.State) :
    Prop where
  run : Strict before → RunsBlock prog res before.vars after.vars after.live body
  writes : after.live = true → BlockChanges (fun x => scalarWritesBlock R x body) before.vars after.vars
  vars : ScalarVars L R P after.vars
  live : after.live = (before.live && fallsBlock body)
  phase : after.phase = before.phase
  quiet : errorEdges after = errorEdges before

/-- Beside a branch `dead` that never finishes, the other branch `kept`
finishes exactly when the branch statement does, and its writes are the
statement's. The condition can take the values `b` and `d` for them. -/
theorem keptBranch {L R : List Name} {P : List (Name × Ty)} {prog res c b d dead kept} {s exit kexit : Check.State}
    (gone : CheckedScalarScope prog L R P res dead (s.taken c b) exit)
    (stays : CheckedScalarScope prog L R P res kept (s.taken c d) kexit)
    (never : exit.live = false) :
    kexit.live = (s.live && ((canTake c b && fallsBlock dead) || (canTake c d && fallsBlock kept))) ∧
      (kexit.live = true → ∀ x, scalarWritesBlock R x kept =
        ((canTake c b && fallsBlock dead && scalarWritesBlock R x dead) ||
          (canTake c d && fallsBlock kept && scalarWritesBlock R x kept))) := by
  have l : exit.live = ((s.live && canTake c b) && fallsBlock dead) := gone.live
  have r : kexit.live = ((s.live && canTake c d) && fallsBlock kept) := stays.live
  rw [never, Bool.and_assoc] at l
  rw [Bool.and_assoc] at r
  constructor
  · rw [r]
    cases hs : s.live with
    | false => rfl
    | true => rw [hs, Bool.true_and] at l; simp [← l]
  · intro h x
    rw [h] at r
    obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp r.symm
    rw [hs, Bool.true_and] at l
    simp [← l, hk]

/-- A branch that never finishes leaves the other branch's exit as the
join. -/
theorem branchOneDead {L R : List Name} {P : List (Name × Ty)} {prog res c yes no} {s left right : Check.State}
    (typed : ScalarTypedAs prog (Strict s) s.vars c .bool)
    (one : CheckedScalarScope prog L R P res yes (s.taken c true) left)
    (two : CheckedScalarScope prog L R P res no (s.taken c false) right) (deadL : left.live = false) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s right := by
  have kept := keptBranch one two deadL
  have names : right.live = true → right.vars.map VarState.name = s.vars.map VarState.name :=
    fun h => (layout_names (two.writes h).layout).symm
  refine ⟨fun strict => ?_, fun h => ⟨[], _, rfl, (two.writes h).congr (kept.2 h)⟩, two.vars, kept.1,
    two.phase, two.quiet⟩
  have run := RunsStmt.branch (typed.strict strict)
    (fun taken => (one.runs (strict.taken taken) deadL).dead right.vars false)
    (fun taken => two.run (strict.taken taken)) (fun h => names (by simpa using h))
  simpa using run

/-- When the else branch never finishes, the join is the then branch's exit. -/
theorem branchOtherDead {L R : List Name} {P : List (Name × Ty)} {prog res c yes no} {s left right : Check.State}
    (typed : ScalarTypedAs prog (Strict s) s.vars c .bool)
    (one : CheckedScalarScope prog L R P res yes (s.taken c true) left)
    (two : CheckedScalarScope prog L R P res no (s.taken c false) right) (deadR : right.live = false) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s left := by
  have kept := keptBranch two one deadR
  have names : left.live = true → left.vars.map VarState.name = s.vars.map VarState.name :=
    fun h => (layout_names (one.writes h).layout).symm
  refine ⟨fun strict => ?_, fun h => ⟨[], _, rfl, (one.writes h).congr fun x =>
      (kept.2 h x).trans (Bool.or_comm _ _)⟩, one.vars, kept.1.trans (by rw [Bool.or_comm]; rfl),
    one.phase, one.quiet⟩
  have run := RunsStmt.branch (typed.strict strict) (fun taken => one.run (strict.taken taken))
    (fun taken => (two.runs (strict.taken taken) deadR).dead left.vars false) (fun h => names (by simpa using h))
  simpa using run

/-- The check of what a join destroys on one side only reads the state. -/
theorem joinEndsReads (prog : Program) (a b s : Check.State) :
    CheckReads (checkJoinEnds prog a b) s (fun _ => True) := by
  unfold checkJoinEnds
  split
  · simp only [bind_pure_unit]
    refine CheckReads.forIn_unit _ _ fun x _ => ?_
    split
    · exact CheckReads.bind (P := fun _ => True) (ScalarAssign.abandonedReads prog s _) fun _ _ => CheckReads.pure _ trivial
    · exact CheckReads.pure _ trivial
  · exact CheckReads.pure _ trivial

/-- The checker's record of events, and what the `break` and `continue`
statements of a loop around leave, take no part in a statement's
certificate. -/
theorem CheckedScalarStmt.events {L R : List Name} {P : List (Name × Ty)} {prog res stmt s t} (checked : CheckedScalarStmt prog L R P res stmt s t)
    (e : List InstEvent) (b c d : Option LoopEdge) {ts : List Clause} (same : ts = s.tries) :
    CheckedScalarStmt prog L R P res stmt s {t with events := e, breaks := b, continues := c, failures := d, tries := ts} :=
  ⟨checked.run, checked.writes, checked.vars, checked.live, checked.phase,
    by
      have quiet := checked.quiet
      simp only [errorEdges, Prod.mk.injEq] at quiet ⊢
      exact ⟨quiet.1, same, quiet.2.2⟩⟩

end MojoGrimoire.Soundness
