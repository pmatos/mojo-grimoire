import MojoGrimoireProofs.Soundness.BranchJoinCheck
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
  have setTo (a b : Check.State) : (set a : CheckM Unit).run b = .ok ((),a) := rfl
  rw [checkStmt, ite_eq_right_of_eq_false _ _ (show (guardedHead c = true) = False by simp [opExpr_unguarded cond]), opExpr_single cond] at ok
  simp only [Bool.false_eq_true, ite_false] at ok
  obtain ⟨⟨⟩,s0,condition,rest⟩ := bind_ok ok
  obtain ⟨same, typed⟩ := checkedScalarCond mode fragment locals.noTemps locals.access cond avoid
    s.changes () s0 condition
  generalize s0.changes = c0 at same
  subst s0
  rw [bindOk _ (get _), bindOk _ (setTo _ _)] at rest
  obtain ⟨⟨⟩,left,hy,rest⟩ := bind_ok rest
  have opened (t : Check.State) (same : t.phantom = s.phantom) (b : Bool) : t.taking c b = t.taken c b :=
    State.taking_eq (same.trans (errorEdges_quiet mode.quiet).2.2.2) (opExpr_uncaught cond) b
  simp only [opened] at hy
  have one' := thenStep _ left ((mode.changes c0).taken c true) locals hy
  have one : CheckedScalarScope prog L R P res yes (s.taken c true) left :=
    ⟨one'.run, one'.writes, one'.vars, one'.live, one'.phase, one'.quiet⟩
  have triesL : left.tries = s.tries := (Prod.mk.inj (Prod.mk.inj one.quiet).2).1
  let start := State.taken
    {s with changes := c0, events := left.events, breaks := left.breaks, continues := left.continues, failures := left.failures, tries := left.tries}
    c false
  have restore : (restoreKeeping (({s with changes := c0} : State).taking c false)).run left = .ok ((),start) := by
    simp only [opened]
    rfl
  rw [bindOk _ (get left), bindOk _ restore] at rest
  obtain ⟨⟨⟩,right,hn,rest⟩ := bind_ok rest
  have quietStart : errorEdges start = errorEdges s := by simp [start, errorEdges, State.taken, triesL]
  have two' := elseStep start right ⟨mode.phase, quietStart.trans mode.quiet⟩ locals hn
  have two : CheckedScalarScope prog L R P res no (s.taken c false) right :=
    ⟨two'.run, two'.writes, two'.vars, two'.live, two'.phase, two'.quiet.trans quietStart⟩
  have triesR : right.tries = s.tries := (Prod.mk.inj (Prod.mk.inj two.quiet).2).1
  rw [bindOk _ (get right)] at rest
  obtain ⟨⟨⟩,joined,ends,rest⟩ := bind_ok rest
  obtain ⟨eqJ, -⟩ := joinEndsReads prog left right right right.changes () joined ends
  have two : CheckedScalarScope prog L R P res no (s.taken c false) joined := by
    rw [eqJ]
    exact ⟨two.run, two.writes, two.vars, two.live, two.phase, two.quiet⟩
  have triesR : joined.tries = s.tries := by rw [eqJ]; exact triesR
  rw [bindOk _ (get joined)] at rest
  change Except.ok (ε := CheckError) ((),
    {joinStates left joined with
      events := joined.events, breaks := joined.breaks, continues := joined.continues, failures := joined.failures, tries := joined.tries}) = _ at rest
  cases rest
  have reachedL : left.phantom = false := (errorEdges_quiet (one.quiet.trans mode.quiet)).2.2.2
  have reachedR : joined.phantom = false := (errorEdges_quiet (two.quiet.trans mode.quiet)).2.2.2
  unfold joinStates
  simp only [reachedL, reachedR, Bool.false_and, Bool.or_false]
  cases liveL : left.live with
  | false =>
    simp only [Bool.not_false, ite_true]
    exact (branchOneDead typed one two liveL).events _ _ _ _ triesR
  | true =>
    cases liveR : joined.live with
    | false =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      exact (branchOtherDead typed one two liveR).events _ _ _ _ triesR
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have l : left.live = ((s.live && canTake c true) && fallsBlock yes) := one.live
      have r : joined.live = ((s.live && canTake c false) && fallsBlock no) := two.live
      rw [liveL] at l
      rw [liveR] at r
      obtain ⟨takenY, fallsY⟩ := Bool.and_eq_true_iff.mp l.symm
      obtain ⟨takenN, fallsN⟩ := Bool.and_eq_true_iff.mp r.symm
      obtain ⟨liveS, takenY⟩ := Bool.and_eq_true_iff.mp takenY
      have takenN := (Bool.and_eq_true_iff.mp takenN).2
      have through : falls (.ifElse c yes no) = true := by simp [falls, takenY, fallsY]
      have same : ∀ x, (scalarWritesBlock R x yes || scalarWritesBlock R x no) =
          scalarWrites R x (.ifElse c yes no) := by
        intro x; simp [scalarWrites, takenY, takenN, fallsY, fallsN]
      have writes := ((one.writes liveL).branches (two.writes liveR)).congr same
      exact .ofScope locals through (fun strict => (scalarBranchEffects (typed.strict strict)
        (one.runs (strict.taken takenY) liveL) (two.runs (strict.taken takenN) liveR) (one.writes liveL)
        (two.writes liveR)))
        writes liveS.symm one.phase (by
          have quiet := one.quiet
          simp only [errorEdges, Prod.mk.injEq] at quiet ⊢
          exact ⟨quiet.1, triesR, quiet.2.2.1, (errorEdges_quiet mode.quiet).2.2.2.symm⟩)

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
      exact checkedBlankListDeclStmt (errorEdges_quiet mode.quiet).2.2.2 locals source.decl_name discard notP named notR elem ok
    · cases init with
      | none =>
        exact checkedDeclStmt mode fragment locals source.decl_name discard notP out notR ty
          (by intro e h; cases h) (by intro e h; cases h) ok
      | some e =>
        rcases expr e rfl with plain | pop
        · exact checkedDeclStmt mode fragment locals source.decl_name discard notP out notR ty
            (by rintro _ ⟨⟩; exact plain.1) (by rintro _ ⟨⟩; exact plain.2) ok
        · obtain ⟨recv, args, rfl, -, -⟩ := opListPop_args pop
          exact checkedPopDeclStmt (errorEdges_quiet mode.quiet).2.2.2 locals source.decl_name discard notP out notR ty
            (checkedOpListPop (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals pop false) ok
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
        exact checkedListMutationAssign locals notL inR notP (checkedOpListPop (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals special false) ok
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
    let start := {s with changes := .empty}
    have clear : (prepareRefs prog stmt).run s = .ok ((), start) :=
      prepareRefs_quiet prog (errorEdges_quiet mode.quiet).1 (errorEdges_quiet mode.quiet).2.2.2 (opStmt_refs hs)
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
