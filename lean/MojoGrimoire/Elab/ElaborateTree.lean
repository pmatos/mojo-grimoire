import MojoGrimoire.Elab.ExitElaboration
import MojoGrimoire.Elab.Elaborate
import MojoGrimoire.Elab.ElaborateCongr

/-!
Elaboration from summaries gives the same statements as elaboration that
computes the slots live before each loop with `liveStmt`. The summaries
find the same slots, perhaps in another order (`treeStmt_mem`), and
elaboration depends only on which slots are live
(`MojoGrimoire.Elab.ElaborateCongr`). So `elabBody`, which reads the
summaries and walks no loop body once for each loop around it (#811), gives
the body that `elabBlockLive` gives (`elabBody_live`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- A loop and the drops after it depend on the members of the sets of slots they drop. -/
theorem loop_out_congr {c : Expr} {D D' E E' : List Place} {Y : List Stmt} (o : List Place)
    (f g : Place → Bool) (h1 : SameMembers D D') (h2 : SameMembers E E') :
    Stmt.whileLoop c (drops o D f ++ Y) :: drops o E g = Stmt.whileLoop c (drops o D' f ++ Y) :: drops o E' g := by
  rw [drops_congr o h1, drops_congr o h2]

/-- Lists chosen alike from lists with the same members have the same members. -/
theorem SameMembers.ite {p : Prop} [Decidable p] {a a' b b' : List Place} (ha : SameMembers a a')
    (hb : SameMembers b b') : SameMembers (if p then a else b) (if p then a' else b') := by
  split <;> assumption

/-- The arms that an `if` reads from arms with the same members have the same members. -/
theorem SameMembers.runArms_fst (r : Bool × Bool) {y y' n n' : List Place} (hy : SameMembers y y')
    (hn : SameMembers n n') : SameMembers (runArms r y n).1 (runArms r y' n').1 := by
  simp only [runArms]; split <;> assumption

/-- The arms that an `if` reads from arms with the same members have the same members. -/
theorem SameMembers.runArms_snd (r : Bool × Bool) {y y' n n' : List Place} (hy : SameMembers y y')
    (hn : SameMembers n n') : SameMembers (runArms r y n).2 (runArms r y' n').2 := by
  simp only [runArms]; split <;> assumption

/-- Closes a goal that two lists built alike from lists with the same members have the same
members. -/
macro "same_members" : tactic => `(tactic| repeat (with_reducible first
  | assumption
  | exact SameMembers.refl _
  | apply SameMembers.union
  | apply SameMembers.diff
  | apply SameMembers.append
  | apply SameMembers.heldBy
  | apply SameMembers.filter
  | apply SameMembers.ite
  | apply SameMembers.runArms_fst
  | apply SameMembers.runArms_snd))

/-- *Theorem: a block finds what it assigns in one pass.* What `elabBlockTree` gives, when
asked, as what its block assigns on every path is `mustWriteBlock` (`mustStep_eq`). -/
theorem elabBlockTree_must (ctx : Ctx) (b : List Stmt) (ts : List LiveTree) (after : List Place) :
    (elabBlockTree ctx b ts after).2.2.get = mustWriteBlock ctx.sl b ctx.mustWrite := by
  match b with
  | [] => simp only [elabBlockTree, mustWriteBlock]; rfl
  | s :: rest =>
    have step := mustStep_eq ctx.prog ctx.sl ctx.env s rest ctx.mustWrite
    simp only [elabBlockTree]
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    rw [hs] at step
    have ih := elabBlockTree_must { ctx with sl := sl', env := env' } rest ts.tail after
    show mustStep ctx.sl s rest (elabBlockTree { ctx with sl := sl', env := env' } rest ts.tail after).2.2.get
      ctx.mustWrite = _
    rw [ih]
    exact step
termination_by structural b

/-- The two sets of destinations have the same slots at each exit. -/
def SameExits (sl : Slots) (x : Exits) : Prop :=
  SameMembers sl.exits.brk x.brk ∧ SameMembers sl.exits.cont x.cont ∧
    SameMembers sl.exits.raised x.raised

theorem SameExits.atLoop {sl : Slots} {x : Exits} (h : SameExits sl x)
    (b : List Stmt) {a a' c c' : List Place} (ha : SameMembers a a') (hc : SameMembers c c') :
    SameExits (sl.inLoop.atLoop b a c) (({sl with exits := x} : Slots).inLoop.atLoop b a' c').exits := by
  rw [inLoop_exits]
  unfold Slots.atLoop Slots.inLoop
  split <;> split <;> first | exact ⟨ha, hc, h.2.2⟩ | exact h

theorem withExits_atLoop (ctx : Ctx) (x : Exits) (b : List Stmt)
    (a a' c c' : List Place) :
    Ctx.withExits {ctx with sl := ctx.sl.inLoop.atLoop b a c}
      ((ctx.withExits x).sl.inLoop.atLoop b a' c').exits =
    {ctx.withExits x with sl := (ctx.withExits x).sl.inLoop.atLoop b a' c'} := by
  unfold Slots.atLoop Slots.inLoop Ctx.withExits
  split <;> split <;> rfl

theorem SameExits.noArm {sl : Slots} {x : Exits} (h : SameExits sl x) (c : Expr) :
    SameExits (sl.noArm c) x := by
  unfold Slots.noArm; split <;> exact h

/-- The destinations in the first block of an `if` headed by `c`. -/
def yesExits (c : Expr) (x : Exits) (D : List Place) : Exits :=
  if guardsBody c then {x with raised := D} else x

theorem SameExits.yesArm {sl : Slots} {x : Exits} (h : SameExits sl x) (c : Expr)
    {D D' : List Place} (hd : SameMembers D D') : SameExits (sl.yesArm c D) (yesExits c x D') := by
  unfold Slots.yesArm yesExits; split
  · exact ⟨h.1, h.2.1, hd⟩
  · exact h

theorem withExits_noArm (ctx : Ctx) (x : Exits) (c : Expr) :
    Ctx.withExits {ctx with sl := ctx.sl.noArm c} x = {ctx.withExits x with sl := (ctx.withExits x).sl.noArm c} := by
  unfold Slots.noArm Ctx.withExits; split <;> rfl

theorem withExits_yesArm (ctx : Ctx) (x : Exits) (c : Expr) (D D' : List Place) :
    Ctx.withExits {ctx with sl := ctx.sl.yesArm c D} (yesExits c x D') =
      {ctx.withExits x with sl := (ctx.withExits x).sl.yesArm c D'} := by
  unfold Slots.yesArm yesExits Ctx.withExits; split <;> rfl

/-- All three destinations may list their live slots in another order. -/
theorem liveStmt_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    {x : Exits} (he : SameExits sl x) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (liveStmt prog sl env s A) (liveStmt prog {sl with exits := x} env s A') := by
  have hex : ExitInputs {sl with exits := x} (Stmt.ownExits s)
      (treeStmt prog {sl with exits := x} env s).hasRaise (exitSummaries sl) A' := by
    refine ⟨fun _ => ?_, fun _ _ d => ?_⟩
    · simp only [exitSummaries, LiveSum.ofPlaces_mem, Bool.false_and, Bool.or_false]
      exact ⟨fun d => (he.1 d).symm, fun d => (he.2.1 d).symm⟩
    · simp only [exitSummaries, LiveSum.ofPlaces_mem, Bool.false_and, Bool.or_false]
      exact (he.2.2 d).symm
  intro d
  rw [treeStmt_mem, treeStmt_inputs prog _ env s A' A' _ (fun d => (LiveSum.id_mem A' d).symm) hex,
    treeStmt_exits prog sl env s x]
  exact LiveSum.mem_congr _ h d

/-- A statement with no nested block emits the same statements regardless
of the destinations. Only its live slots can depend on them. -/
theorem simple_out_exits (ctx : Ctx) (x : Exits) (s : Stmt)
    (hs : match s with | .ifElse .. | .whileLoop .. => False | _ => True) (A : List Place) :
    (elabStmtLive (ctx.withExits x) s A).2 = (elabStmtLive ctx s A).2 := by
  cases s <;> try exact hs.elim
  all_goals simp only [elabStmtLive, elabReturn_exits, valueOf_exits, elabExpr_exits, elabAssign_exits,
    elabPrintArgs_exits, consumedIn_exits, consumedList_exits, partlyMoved_exits, keptSlots_exits,
    withExits_sl, dying_exits] <;> try rfl

/-- Given two orders of the live slots, a statement without a block
emits the same explicit statements. -/
theorem simple_out_congr (ctx : Ctx) (s : Stmt)
    (hs : match s with | .ifElse .. | .whileLoop .. => False | _ => True)
    {A A' : List Place} (h : SameMembers A A') :
    (elabStmtLive ctx s A).2 = (elabStmtLive ctx s A').2 := by
  cases s <;> try exact hs.elim
  all_goals simp only [elabStmtLive]
  case decl _ _ init =>
    cases init <;> simp only [Option.map_none, Option.map_some] <;> (try rw [elabExpr_congr _ _ _ h]) <;>
      rw [dying_congr _ _ _ h, retained_congr _ _ h]
  case assign p e => exact elabAssign_congr ctx p e h
  case refDecl _ e => rw [elabExpr_congr ctx true e h, dying_congr _ _ _ h, retained_congr _ _ h]
  case expr e => rw [elabExpr_congr ctx true e h, dying_congr _ _ _ h, retained_congr _ _ h]
  case discard e => rw [elabExpr_congr ctx false e h, dying_congr _ _ _ h, retained_congr _ _ h]
  case print args => rw [elabPrintArgs_congr ctx args h, dying_congr _ _ _ h, retained_congr _ _ h]

theorem heldBy_exits (sl : Slots) (x : Exits) (d D : List Place) :
    heldBy {sl with exits := x} d D = heldBy sl d D := rfl

theorem withExits_env (ctx : Ctx) (x : Exits) :
    (ctx.withExits x).env = ctx.env := rfl

/-- Where an error goes keeps the same members for agreeing destinations. -/
theorem raiseDest_same {sl : Slots} {x : Exits} (he : SameExits sl x) {A A' : List Place}
    (h : SameMembers A A') : SameMembers (sl.raiseDest A) (({sl with exits := x} : Slots).raiseDest A') := by
  unfold Slots.raiseDest
  split
  · next hr => simp only [hr]; exact SameMembers.refl _
  · next hr => simp only [hr]; exact he.2.2
  · next hr => simp only [hr]; exact h

mutual
/-- Elaboration agrees for any ordering of the live slots at the exits
and after the statement. -/
theorem elabStmtTree_exits (ctx : Ctx) (s : Stmt) (x : Exits) (he : SameExits ctx.sl x)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).1
      (elabStmtLive (ctx.withExits x) s A').1 ∧
    (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).2 = (elabStmtLive (ctx.withExits x) s A').2 := by
  match s with
  | .ifElse c a b =>
    obtain ⟨hn, hn2⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.noArm c} b x (he.noArm c) h
    obtain ⟨hr, -⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.noArm c} b x (he.noArm c)
      (raiseDest_same he h)
    rw [withExits_noArm] at hn hn2 hr
    have hd := SameMembers.ite (p := (c == .call "$finally" []) = true) hr (SameMembers.union hn h)
    obtain ⟨hy, hy2⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.yesArm c _} a _ (he.yesArm c hd) h
    obtain ⟨-, hg2⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.yesArm c _} a _ (he.yesArm c hd)
      (SameMembers.ite (p := (c == .call "$finally" []) = true) (SameMembers.union hn hd)
        (SameMembers.ite (p := (armsRun ctx.prog c a).2 = true) hd h))
    have hk := SameMembers.ite (p := (c == .call "$finally" []) = true) hd hn
    rw [withExits_yesArm] at hy hy2 hg2
    simp only [treeBlock_yesArm ctx.prog ctx.sl ctx.env c a _ []] at hy hy2 hg2
    have hb := SameMembers.union (SameMembers.runArms_fst (armsRun ctx.prog c a) hy hn)
      (SameMembers.runArms_snd (armsRun ctx.prog c a) hy hn)
    simp only [elabStmtTree, elabStmtLive, elabIfWith, treeStmt, LiveTree.kids, elabExpr_exits,
      consumedIn_exits, withExits_sl, withExits_prog, uses_exits, moves_exits, heldBy_exits]
      at hn hn2 hr hy hy2 hg2 hb hk ⊢
    rw [hy2, hn2, elabExpr_congr ctx true c hb]
    refine ⟨?_, ?_⟩
    · same_members
    · split
      · rw [hg2, tryEarly_congr ctx.prog ctx.owned (SameMembers.diff hn h), spareFor_congr hk]
        by_cases hf : (c == Expr.call "$finally" []) = true <;>
          simp only [hf, ↓reduceIte, Bool.false_eq_true] at hy hd hb ⊢
        all_goals split <;> congr 1
        all_goals
          first | apply drops_congr | congr 2 <;> apply drops_congr
          all_goals same_members
          all_goals exact fun _ => rfl
      · congr 3 <;> apply drops_congr <;> same_members
  | .whileLoop c body =>
    let entry := (treeStmt ctx.prog ctx.sl ctx.env (.whileLoop c body)).sum.toList A
    let old := liveStmt (ctx.withExits x).prog (ctx.withExits x).sl (ctx.withExits x).env (.whileLoop c body) A'
    have hentry : SameMembers entry old := fun d => by
      unfold entry
      rw [LiveSum.contains_toList, ← treeLoop_mem]
      exact liveStmt_exits _ _ _ _ he h d
    let head := diff entry (tempsIn c)
    let prev := diff old (tempsIn c)
    have hh := SameMembers.diff hentry (SameMembers.refl (tempsIn c))
    obtain ⟨hl, hl2⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.inLoop.atLoop body A head}
      body ((ctx.withExits x).sl.inLoop.atLoop body A' prev).exits (he.atLoop body h hh) hh
    rw [withExits_atLoop, treeBlock_atLoop] at hl hl2
    have expr := elabExpr_congr ctx false c
      (SameMembers.union (SameMembers.refl (locSlots ctx.prog ctx.sl ctx.env c)) (SameMembers.union hl h))
    simp only [head, prev, entry, old, treeStmt, LiveTree.sum, Thunk.get, withExits_sl,
      withExits_env, withExits_prog] at hl hl2 expr hentry hh
    simp only [elabStmtTree, elabStmtLive, elabLoopWith, treeStmt, LiveTree.sum, Thunk.get, LiveTree.kids,
      withExits_sl, withExits_prog, withExits_env, elabExpr_exits, consumedIn_exits, moves_exits, locSlots_exits]
    rw [hl2, expr]
    exact ⟨hentry, loop_out_congr _ _ _ (by same_members) (by same_members)⟩
  | .loopExit _ | .ret _ | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl .. | .assign ..
  | .expr _ | .discard _ | .print _ =>
    simp only [elabStmtTree]
    rw [simple_out_exits _ _ _ (by trivial)]
    refine ⟨?_, simple_out_congr _ _ (by trivial) h⟩
    simp only [elabStmtLive]
    exact liveStmt_exits _ _ _ _ he h
termination_by structural s

/-- A block also preserves the two destination sets across declarations. -/
theorem elabBlockTree_exits (ctx : Ctx) (b : List Stmt) (x : Exits) (he : SameExits ctx.sl x)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).1
      (elabBlockLive (ctx.withExits x) b A').1 ∧
    (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).2.1 = (elabBlockLive (ctx.withExits x) b A').2 := by
  match b with
  | [] => simp only [elabBlockTree, elabBlockLive]; exact ⟨h, trivial⟩
  | s :: rest =>
    simp only [elabBlockTree, elabBlockLive, treeBlock, withExits_sl, withExits_prog, withExits_env, scopeAfter_exits]
    have hsx := scopeAfter_keeps_exits ctx.sl ctx.prog ctx.env s
    rcases hs : scopeAfter ctx.prog ctx.sl ctx.env s with ⟨sl', env'⟩
    rw [hs] at hsx
    have he' : SameExits sl' x := by unfold SameExits; rw [show sl'.exits = _ from hsx]; exact he
    simp only [List.tail_cons, List.headD_cons]
    obtain ⟨ht, ht2⟩ := elabBlockTree_exits { ctx with sl := sl', env := env' } rest x he' h
    rw [elabBlockTree_must, mustWriteBlock_exits sl' x]
    obtain ⟨hs1, hs2⟩ := elabStmtTree_exits { ctx with mustWrite := mustWriteBlock sl' rest ctx.mustWrite } s x he ht
    refine ⟨hs1, ?_⟩
    rw [hs2, ht2]
    rfl
termination_by structural b
end

/-- The explicit statement and the live slots agree for every statement. -/
theorem elabStmtTree_live (ctx : Ctx) (s : Stmt) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).1 (elabStmtLive ctx s A').1 ∧
      (elabStmtTree ctx s (treeStmt ctx.prog ctx.sl ctx.env s) A).2 = (elabStmtLive ctx s A').2 :=
  elabStmtTree_exits ctx s ctx.sl.exits ⟨SameMembers.refl _, SameMembers.refl _, SameMembers.refl _⟩ h

/-- The explicit block and the live slots agree for every block. -/
theorem elabBlockTree_live (ctx : Ctx) (b : List Stmt) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).1 (elabBlockLive ctx b A').1 ∧
      (elabBlockTree ctx b (treeBlock ctx.prog ctx.sl ctx.env b) A).2.1 = (elabBlockLive ctx b A').2 :=
  elabBlockTree_exits ctx b ctx.sl.exits ⟨SameMembers.refl _, SameMembers.refl _, SameMembers.refl _⟩ h

/-- The first block of a `try` elaborates alike for two orders of the slots
where its errors go. -/
theorem elabBlockLive_yesArm (ctx : Ctx) (c : Expr) (b : List Stmt) {D D' A A' : List Place}
    (hd : SameMembers D D') (h : SameMembers A A') :
    SameMembers (elabBlockLive {ctx with sl := ctx.sl.yesArm c D} b A).1
      (elabBlockLive {ctx with sl := ctx.sl.yesArm c D'} b A').1 ∧
    (elabBlockLive {ctx with sl := ctx.sl.yesArm c D} b A).2 =
      (elabBlockLive {ctx with sl := ctx.sl.yesArm c D'} b A').2 := by
  have he : SameExits ctx.sl ctx.sl.exits := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := elabBlockTree_live {ctx with sl := ctx.sl.yesArm c D} b (SameMembers.refl A)
  obtain ⟨k1, k2⟩ := elabBlockTree_exits {ctx with sl := ctx.sl.yesArm c D} b _ (he.yesArm c hd) h
  rw [withExits_yesArm] at k1 k2
  exact ⟨fun d => (h1 d).symm.trans (k1 d), h2.symm.trans k2⟩

/-- A body elaborated from its summaries is the body that `elabBlockLive` elaborates, the
elaboration that walks each loop's body to find the slots live before it. -/
theorem elabBody_live (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (body : List Stmt) (entry : List Place) :
    elabBody prog sl env params body entry =
      let declared := union params (declaredBlock body).reverse
      let owned := declared.flatMap fun p => p :: sl.partsIn p
      let orphans := sl.parts.filter fun q =>
        !(declared.any fun p => (splitPlace p).1 == (splitPlace q).1)
      let owned := orphans ++ owned
      let paramsAndParts := orphans ++ params.flatMap fun p => p :: sl.partsIn p
      let block := elabBlockLive ⟨prog, sl, owned, env, paramsAndParts, false, [], false⟩ body sl.kept
      drops owned (diff (params ++ entry) block.1) ++ block.2 := by
  simp only [elabBody]
  have h := fun ctx => elabBlockTree_live (A := sl.kept) (A' := sl.kept) ctx body (SameMembers.refl _)
  rw [SameMembers.diff_right _ (h _).1, (h _).2]

end MojoGrimoire.Elab
