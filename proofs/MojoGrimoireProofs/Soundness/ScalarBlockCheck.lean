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

/-!
Checking and running a source block of the fragment of list locals
proceed statement by statement. Each nested scope removes its own
declarations, of scalars, lists and references, and retains assignments to the
enclosing cells. The induction follows the source syntax, including
both branches, the body that may run repeatedly in a while loop,
calls to the functions of a program of the fragment, and `return`.
Code after a `return` is unreachable: the checker checks only its names
and types there, and the interpreter never runs it.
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
  quiet : after.allChecks = before.allChecks

/-- Beside a branch `dead` that never finishes, the other branch `kept`
finishes exactly when the branch statement does, and its writes are the
statement's. -/
theorem keptBranch {L R : List Name} {P : List (Name × Ty)} {prog res s dead kept} {exit kexit : Check.State}
    (gone : CheckedScalarScope prog L R P res dead s exit) (stays : CheckedScalarScope prog L R P res kept s kexit)
    (never : exit.live = false) :
    kexit.live = (s.live && (fallsBlock dead || fallsBlock kept)) ∧
      (kexit.live = true → ∀ x, scalarWritesBlock R x kept =
        ((fallsBlock dead && scalarWritesBlock R x dead) || (fallsBlock kept && scalarWritesBlock R x kept))) := by
  have l := gone.live
  rw [never] at l
  constructor
  · rw [stays.live]
    cases hs : s.live with
    | false => rfl
    | true => rw [hs, Bool.true_and] at l; simp [← l]
  · intro h x
    have r := stays.live
    rw [h] at r
    obtain ⟨hs, hk⟩ := Bool.and_eq_true_iff.mp r.symm
    rw [hs, Bool.true_and] at l
    simp [← l, hk]

/-- A branch that never finishes leaves the other branch's exit as the
join. -/
theorem branchOneDead {L R : List Name} {P : List (Name × Ty)} {prog res s c yes no} {left right : Check.State}
    (typed : ScalarTypedAs prog (Strict s) s.vars c .bool)
    (one : CheckedScalarScope prog L R P res yes s left) (two : CheckedScalarScope prog L R P res no s right)
    (deadL : left.live = false) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s right := by
  have kept := keptBranch one two deadL
  have names : right.live = true → right.vars.map VarState.name = s.vars.map VarState.name :=
    fun h => (layout_names (two.writes h).layout).symm
  refine ⟨fun strict => ?_, fun h => ⟨[], _, rfl, (two.writes h).congr (kept.2 h)⟩, two.vars, kept.1,
    two.phase, two.quiet⟩
  have run := RunsStmt.branch (typed.strict strict) ((one.runs strict deadL).dead right.vars false)
    (two.run strict) (fun h => names (by simpa using h))
  simpa using run

/-- When the else branch never finishes, the join is the then branch's exit. -/
theorem branchOtherDead {L R : List Name} {P : List (Name × Ty)} {prog res s c yes no} {left right : Check.State}
    (typed : ScalarTypedAs prog (Strict s) s.vars c .bool)
    (one : CheckedScalarScope prog L R P res yes s left) (two : CheckedScalarScope prog L R P res no s right)
    (deadR : right.live = false) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s left := by
  have kept := keptBranch two one deadR
  have names : left.live = true → left.vars.map VarState.name = s.vars.map VarState.name :=
    fun h => (layout_names (one.writes h).layout).symm
  refine ⟨fun strict => ?_, fun h => ⟨[], _, rfl, (one.writes h).congr fun x =>
      (kept.2 h x).trans (Bool.or_comm _ _)⟩, one.vars, kept.1.trans (by rw [Bool.or_comm]; rfl),
    one.phase, one.quiet⟩
  have run := RunsStmt.branch (typed.strict strict) (one.run strict)
    ((two.runs strict deadR).dead left.vars false) (fun h => names (by simpa using h))
  simpa using run

/-- The checker's record of events, and what the `break` and `continue`
statements of a loop around leave, take no part in a statement's
certificate. -/
theorem CheckedScalarStmt.events {L R : List Name} {P : List (Name × Ty)} {prog res stmt s t} (checked : CheckedScalarStmt prog L R P res stmt s t)
    (e : List InstEvent) (b c : Option LoopEdge) :
    CheckedScalarStmt prog L R P res stmt s {t with events := e, breaks := b, continues := c} :=
  ⟨checked.run, checked.writes, checked.vars, checked.live, checked.phase, checked.quiet⟩

/-- Successful checking of both branches joins their scalar effects and
frames. A branch that never finishes takes no part in the join. -/
theorem checkedBranchStmt {L R : List Name} {P : List (Name × Ty)} {prog sig res s s' c yes no} (mode : ScalarMode s)
    (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars) (cond : opExpr prog P c = true)
    (avoid : opListUses prog L R c = true)
    (thenStep : ∀ a b : Check.State, ScalarMode a → ScalarVars L R P a.vars →
      (checkScope prog sig yes).run a = .ok ((),b) → CheckedScalarScope prog L R P res yes a b)
    (elseStep : ∀ a b : Check.State, ScalarMode a → ScalarVars L R P a.vars →
      (checkScope prog sig no).run a = .ok ((),b) → CheckedScalarScope prog L R P res no a b)
    (ok : (checkStmt prog sig (.ifElse c yes no)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L R P res (.ifElse c yes no) s s' := by
  have get (t : Check.State) : (MonadState.get : CheckM State).run t = .ok (t,t) := rfl
  rw [checkStmt] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨same, typed⟩ := checkedScalarCond mode fragment locals.noTemps locals.access cond avoid
    s.changes () s0 condition
  generalize s0.changes = c0 at same
  subst s0
  rw [bindOk _ (get _)] at rest
  obtain ⟨⟨⟩,left,hy,rest⟩ := bind_ok rest
  have one' := thenStep _ left (mode.changes c0) locals hy
  have one : CheckedScalarScope prog L R P res yes s left :=
    ⟨one'.run, one'.writes, one'.vars, one'.live, one'.phase, one'.quiet⟩
  let start := {s with changes := c0, events := left.events, breaks := left.breaks,
                       continues := left.continues}
  have restore : (restoreKeeping {s with changes := c0}).run left = .ok ((),start) := rfl
  rw [bindOk _ (get left), bindOk _ restore] at rest
  obtain ⟨⟨⟩,right,hn,rest⟩ := bind_ok rest
  have two' := elseStep start right ⟨mode.phase, mode.quiet⟩ locals hn
  have two : CheckedScalarScope prog L R P res no s right :=
    ⟨two'.run, two'.writes, two'.vars, two'.live, two'.phase, two'.quiet⟩
  rw [bindOk _ (get right)] at rest
  change Except.ok (ε := CheckError) ((), {joinStates left right with events := right.events,
                                                                      breaks := right.breaks, continues := right.continues}) = _ at rest
  cases rest
  unfold joinStates
  cases liveL : left.live with
  | false =>
    simp only [Bool.not_false, ite_true]
    exact (branchOneDead typed one two liveL).events _ _ _
  | true =>
    cases liveR : right.live with
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      exact (branchOtherDead typed one two liveR).events _ _ _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have liveS : s.live = true := by
        have := one.live; rw [liveL] at this; exact (Bool.and_eq_true_iff.mp this.symm).1
      have fallsY : fallsBlock yes = true := by
        have := one.live; rw [liveL] at this; exact (Bool.and_eq_true_iff.mp this.symm).2
      have fallsN : fallsBlock no = true := by
        have := two.live; rw [liveR] at this; exact (Bool.and_eq_true_iff.mp this.symm).2
      have through : falls (.ifElse c yes no) = true := by
        show (fallsBlock yes || fallsBlock no) = true
        rw [fallsY]; rfl
      have same : ∀ x, (scalarWritesBlock R x yes || scalarWritesBlock R x no) =
          scalarWrites R x (.ifElse c yes no) := by
        intro x
        show _ = ((fallsBlock yes && _) || (fallsBlock no && _))
        rw [fallsY, fallsN, Bool.true_and, Bool.true_and]
      have writes := ((one.writes liveL).branches (two.writes liveR)).congr same
      exact .ofScope locals through (fun strict => (scalarBranchEffects (typed.strict strict)
        (one.runs strict liveL) (two.runs strict liveR) (one.writes liveL) (two.writes liveR)))
        writes liveS.symm one.phase one.quiet

mutual
/-- A statement of the fragment holds no `break` or `continue`. -/
theorem opStmt_ownExits {prog : Program} {L R : List Name} {P : List (Name × Ty)} :
    (s : Stmt) → opStmt prog L R P s = true → Stmt.ownExits s = false
  | .ifElse _ yes no, h => by
    simp only [opStmt, Bool.and_eq_true] at h
    simp [Stmt.ownExits, opBlock_ownExits yes h.1.2, opBlock_ownExits no h.2]
  | .loopExit _, h => by simp [opStmt] at h
  | .pass, _ | .expr _, _ | .ret _, _ | .decl .., _ | .assign .., _ | .print _, _
  | .whileLoop .., _ | .refDecl .., _ | .discard _, _ | .drop _, _ | .dropIfPresent _, _ => rfl

/-- A block of the fragment holds no `break` or `continue`. -/
theorem opBlock_ownExits {prog : Program} {L R : List Name} {P : List (Name × Ty)} :
    (b : List Stmt) → opBlock prog L R P b = true → blockOwnExits b = false
  | [], _ => rfl
  | s :: rest, h => by
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [blockOwnExits, opStmt_ownExits s hs, opBlock_ownExits rest hr]
end

mutual
/-- Every checked source statement of the fragment, in a function with
scalar parameters, no origin and the list variables `L`, runs in its frame
where the checker validates ownership, at every budget at which every
function is safe to call with less fuel. In either phase, reachable or
not, the checker's state keeps the frame's shape. -/
theorem checkedStmtRun {L R : List Name} {P : List (Name × Ty)} (stmt : Stmt) {prog sig s s'} (fragment : OpFunctions prog)
    (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (result : ValueTy sig.result)
    (mode : ScalarMode s) (locals : ScalarVars L R P s.vars)
    (scalar : opStmt prog L R P stmt = true) (source : stmt.IsSource) (ok : (checkStmt prog sig stmt).run s = .ok ((),s')) :
    CheckedScalarStmt prog L R P sig.result stmt s s' := by
  match stmt with
  | .pass =>
    simp only [checkStmt] at ok
    exact checkedPassStmt locals ok
  | .decl x t init =>
    simp only [checkStmt] at ok
    by_cases discard : x = "_"
    · subst discard
      exact checkedDiscardDeclStmt mode fragment locals scalar ok
    have notP : P.lookup x = none := by simpa using (opStmt_decl scalar).1
    have notR := opStmt_decl_notRef scalar
    rcases (opStmt_decl scalar).2 with ⟨named, literal | blank⟩ | ⟨out, ty, expr⟩
    · obtain ⟨u, es, rfl, rfl, elem, avoid, fields⟩ := opListInit_parts literal
      exact checkedListDeclStmt mode fragment locals source.decl_name discard notP named notR elem fields avoid ok
    · obtain ⟨u, rfl, rfl, elem⟩ := opBlankListDecl_parts blank
      exact checkedBlankListDeclStmt locals source.decl_name discard notP named notR elem ok
    · cases init with
      | none =>
        exact checkedDeclStmt mode fragment locals source.decl_name discard notP out notR ty
          (by intro e h; cases h) (by intro e h; cases h) ok
      | some e =>
        rcases expr e rfl with plain | pop
        · exact checkedDeclStmt mode fragment locals source.decl_name discard notP out notR ty
            (by rintro _ ⟨⟩; exact plain.1) (by rintro _ ⟨⟩; exact plain.2) ok
        · obtain ⟨recv, args, rfl, -, -⟩ := opListPop_args pop
          exact checkedPopDeclStmt locals source.decl_name discard notP out notR ty
            (checkedOpListPop mode fragment locals pop false) ok
  | .assign (.var x) e =>
    simp only [checkStmt] at ok
    simp only [opStmt, Bool.and_eq_true, Bool.or_eq_true] at scalar
    by_cases inR : x ∈ R
    · rcases scalar.2 with plain | ⟨notR, -⟩
      · exact checkedRefAssignStmt mode fragment locals inR plain.1 plain.2 ok
      · simp [inR] at notR
    rcases scalar.2 with plain | ⟨-, special⟩
    · exact checkedAssignStmt mode fragment locals inR plain.1 plain.2 ok
    · split at special
      · obtain ⟨u, es, rfl, elem, uses, exprs⟩ := opListLiteralValue_parts special
        exact checkedListLiteralAssign mode fragment locals inR elem exprs uses ok
      · rename_i out
        have notP : P.lookup x = none := by simpa using scalar.1
        have notL : x ∉ L := by simpa using out
        obtain ⟨recv, args, rfl, -, -⟩ := opListPop_args special
        exact checkedListMutationAssign locals notL inR notP (checkedOpListPop mode fragment locals special false) ok
  | .assign (.index (.var x) i) e =>
    simp only [checkStmt] at ok
    simp only [opStmt, Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at scalar
    obtain ⟨⟨⟨⟨⟨named, notP⟩, index⟩, indexUses⟩, rhs⟩, rhsUses⟩ := scalar
    exact checkedListElementAssign mode fragment locals named notP index indexUses rhs rhsUses ok
  | .refDecl x e =>
    simp only [checkStmt] at ok
    obtain ⟨y, rfl, named, out, notP, outY, notPY⟩ := opStmt_refDecl scalar
    have ordinary : isTempName x = false := by
      simp only [Stmt.IsSource, Stmt.sourceSyntax, Bool.and_eq_true, Bool.not_eq_true'] at source
      exact source.1
    exact checkedRefDeclStmt locals ordinary named out notP outY notPY ok
  | .print args =>
    simp only [checkStmt] at ok
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true] at scalar
    exact checkedPrintStmt mode fragment locals (fun e mem => (scalar e mem).1)
      (fun e mem => (scalar e mem).2) ok
  | .ifElse c yes no =>
    simp only [opStmt, Bool.and_eq_true] at scalar
    obtain ⟨⟨⟨hc, ac⟩, hy⟩, hn⟩ := scalar
    obtain ⟨scy, sn⟩ := Bool.and_eq_true_iff.mp source
    obtain ⟨_, sy⟩ := Bool.and_eq_true_iff.mp scy
    exact checkedBranchStmt mode fragment locals hc ac
      (fun a b md vs => checkedScopeRun yes (s := a) (s' := b) fragment origin params result md vs hy sy)
      (fun a b md vs => checkedScopeRun no (s := a) (s' := b) fragment origin params result md vs hn sn) ok
  | .whileLoop c body =>
    simp only [opStmt, Bool.and_eq_true] at scalar
    obtain ⟨⟨hc, ac⟩, hb⟩ := scalar
    obtain ⟨_, sb⟩ := Bool.and_eq_true_iff.mp source
    exact checkedWhileStmt mode fragment locals hc ac (opBlock_ownExits body hb)
      (fun a b md vs => checkedScopeRun body (s := a) (s' := b) fragment origin params result md vs hb sb) ok
  | .expr e =>
    rcases opStmt_expr scalar with plain | mutation
    · rw [Check.checkStmt_expr] at ok
      exact checkedExprStmt mode locals fragment plain.1 plain.2 ok
    · exact checkedOpListMutationStmt mode fragment locals mutation ok
  | .ret value =>
    simp only [checkStmt] at ok
    refine checkedRetStmt mode fragment locals origin params result (fun e h => ?_) (fun e h => ?_) ok
    · subst h
      simp only [opStmt, Bool.and_eq_true] at scalar
      exact scalar.1
    · subst h
      simp only [opStmt, Bool.and_eq_true] at scalar
      exact scalar.2
  | .assign (.field ..) _ | .assign (.transferred _) _
  | .assign (.index (.field ..) _) _ | .assign (.index (.index ..) _) _
  | .assign (.index (.transferred _) _) _
  | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at scalar
termination_by (sizeOf stmt, 0)

/-- Each checked statement supplies the frame and checker information for
the tail, which runs only if the statement may finish. -/
theorem checkedBlockRun {L R : List Name} {P : List (Name × Ty)} (body : List Stmt) {prog sig s s'} (fragment : OpFunctions prog)
    (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (result : ValueTy sig.result)
    (mode : ScalarMode s) (locals : ScalarVars L R P s.vars)
    (scalar : opBlock prog L R P body = true) (source : sourceBlock body = true)
    (ok : (checkBlock prog sig body).run s = .ok ((),s')) : CheckedScalarBlock prog L R P sig.result body s s' := by
  match body with
  | [] =>
    rw [checkBlock] at ok
    change Except.ok (ε := CheckError) ((),s) = _ at ok
    cases ok
    refine ⟨fun strict => ?_, fun _ => BlockChanges.unchanged _, locals, by simp [fallsBlock], rfl, rfl⟩
    change RunsBlock prog sig.result s.vars s.vars s.live []
    rw [strict.1]
    exact RunsBlock.nil _ _ _
  | stmt :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp scalar
    obtain ⟨ss, sr⟩ := Bool.and_eq_true_iff.mp source
    let start := {s with changes := []}
    have clear : (modify (fun st : Check.State => {st with changes := []}) : CheckM Unit).run s = .ok ((),start) := rfl
    rw [checkBlock, bindOk _ clear] at ok
    obtain ⟨⟨⟩,mid,one,tail⟩ := bind_ok ok
    have first := checkedStmtRun stmt (s := start) fragment origin params result ⟨mode.phase, mode.quiet⟩
      locals hs ss one
    have last := checkedBlockRun rest (s := mid) fragment origin params result
      (first.mode ⟨mode.phase, mode.quiet⟩) first.vars hr sr tail
    have midLive : s'.live = true → mid.live = true := fun h => by
      rw [last.live] at h; exact (Bool.and_eq_true_iff.mp h).1
    refine ⟨fun strict => RunsBlock.cons (first.run strict) fun alive =>
        last.run ⟨alive, first.phase.trans strict.2⟩,
      fun h => (first.writes (midLive h)).then_ (last.writes h), last.vars, ?_,
      last.phase.trans first.phase, last.quiet.trans first.quiet⟩
    rw [last.live, first.live]
    simp only [fallsBlock, Bool.and_assoc]
    rfl
termination_by (sizeOf body, 1)

/-- Leaving a nested block restores the enclosing scope while retaining outer assignments. -/
theorem checkedScopeRun {L R : List Name} {P : List (Name × Ty)} (body : List Stmt) {prog sig s s'} (fragment : OpFunctions prog)
    (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm)
    (result : ValueTy sig.result)
    (mode : ScalarMode s) (locals : ScalarVars L R P s.vars)
    (scalar : opBlock prog L R P body = true) (source : sourceBlock body = true)
    (ok : (checkScope prog sig body).run s = .ok ((),s')) : CheckedScalarScope prog L R P sig.result body s s' := by
  have get : (MonadState.get : CheckM State).run s = .ok (s,s) := rfl
  rw [checkScope, bindOk _ get] at ok
  obtain ⟨⟨⟩,mid,inside,exit⟩ := bind_ok ok
  have block := checkedBlockRun body fragment origin params result mode locals scalar source inside
  obtain ⟨vars, live', phase', quiet'⟩ := checkedScopeExit s.vars.length exit
  refine ⟨fun strict => ?_, fun h => ?_, ?_, live'.trans block.live, phase'.trans block.phase,
    quiet'.trans block.quiet⟩
  · rw [vars, live']; exact (block.run strict).scoped (.refl _)
  · rw [vars]; exact (block.writes (live' ▸ h)).outer
  · rw [vars]; exact block.vars.drop _
termination_by (sizeOf body, 2)
end

end MojoGrimoire.Soundness
