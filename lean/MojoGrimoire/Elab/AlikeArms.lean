import MojoGrimoire.Elab.ExitElaboration
import MojoGrimoire.Elab.Elaborate
import MojoGrimoire.Elab.ElaborateCongr

/-!
What completing a statement with blocks depends on. The slots live after it
and where its ways out go may be listed in any order: an `if`, the copies of
a cleanup and the value of a `return` come out the same (`elabIfWith_same`,
`elabReturn_same`). `MojoGrimoire.Elab.ElaborateTree` needs this, since the
summaries of liveness find the same slots as `liveStmt` in another order.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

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

/-- Two sets of destinations have the same slots at each way out. -/
def AlikeExits (x y : Exits) : Prop := ∀ w, SameMembers (x.at w) (y.at w)

/-- The two sets of destinations have the same slots at each way out. -/
def SameExits (sl : Slots) (x : Exits) : Prop := AlikeExits sl.exits x

theorem SameExits.atLoop {sl : Slots} {x : Exits} (h : SameExits sl x)
    {a a' c c' : List Place} (ha : SameMembers a a') (hc : SameMembers c c') :
    SameExits (sl.atLoop a c) (({sl with exits := x} : Slots).atLoop a' c').exits := by
  rintro (⟨_ | _ | _⟩ | _ | _ | _)
  · exact ha
  · exact hc
  · exact h (.exit .nextCase)
  · exact h .raised
  · exact h .returned
  · exact h .around

theorem withExits_atLoop (ctx : Ctx) (x : Exits) (a a' c c' : List Place) :
    Ctx.withExits {ctx with sl := ctx.sl.atLoop a c} ((ctx.withExits x).sl.atLoop a' c').exits =
    {ctx.withExits x with sl := (ctx.withExits x).sl.atLoop a' c'} := rfl

theorem SameExits.noArm {sl : Slots} {x : Exits} (h : SameExits sl x) (c : Expr) :
    SameExits (sl.noArm c) x := by
  unfold Slots.noArm; split <;> exact h

theorem SameExits.yesArm {sl : Slots} {x : Exits} (h : SameExits sl x) (c : Expr)
    {y z : Exits} (hd : AlikeExits y z) :
    SameExits (sl.yesArm c y) (({sl with exits := x} : Slots).yesArm c z).exits := by
  unfold Slots.yesArm; split
  · exact hd
  split
  · exact hd
  · split
    · rintro (⟨_ | _ | _⟩ | _ | _ | _)
      · exact h (.exit .breakLoop)
      · exact h (.exit .continueLoop)
      · exact h (.exit .nextCase)
      · exact hd .raised
      · exact h .returned
      · exact hd .around
    · split
      · rintro (⟨_ | _ | _⟩ | _ | _ | _)
        · exact h (.exit .breakLoop)
        · exact h (.exit .continueLoop)
        · exact hd (.exit .nextCase)
        · exact h .raised
        · exact h .returned
        · exact h .around
      · exact h

theorem withExits_noArm (ctx : Ctx) (x : Exits) (c : Expr) :
    Ctx.withExits {ctx with sl := ctx.sl.noArm c} x = {ctx.withExits x with sl := (ctx.withExits x).sl.noArm c} := by
  unfold Slots.noArm Ctx.withExits; split <;> rfl

theorem withExits_yesArm (ctx : Ctx) (x : Exits) (c : Expr) (y z : Exits) :
    Ctx.withExits {ctx with sl := ctx.sl.yesArm c y} ((ctx.withExits x).sl.yesArm c z).exits =
      {ctx.withExits x with sl := (ctx.withExits x).sl.yesArm c z} := by
  unfold Slots.yesArm Ctx.withExits; split
  · rfl
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Every destination may list its live slots in another order. -/
theorem liveStmt_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    {x : Exits} (he : SameExits sl x) {A A' : List Place} (h : SameMembers A A') :
    SameMembers (liveStmt prog sl env s A) (liveStmt prog {sl with exits := x} env s A') := by
  have hex : ExitInputs {sl with exits := x}
      (fun w => (treeStmt prog {sl with exits := x} env s).leaves w) (exitSummaries sl) A' := by
    intro w _ _ d
    simp only [exitSummaries, LiveSum.ofPlaces_mem, Bool.false_and, Bool.or_false]
    exact (he w d).symm
  intro d
  rw [treeStmt_mem, treeStmt_inputs prog _ env s A' A' _ (fun d => (LiveSum.id_mem A' d).symm) hex,
    treeStmt_exits prog sl env s x]
  exact LiveSum.mem_congr _ h d

/-- The summaries of a block find the slots that are live before it when
every destination may list its slots in another order. -/
theorem blockSum_exits (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    {x : Exits} (he : SameExits sl x) {A A' : List Place} (h : SameMembers A A') :
    SameMembers ((blockSum (treeBlock prog sl env b) (exitSummaries sl)).toList A)
      (liveBlock prog {sl with exits := x} env b A') := by
  have hex : ExitInputs {sl with exits := x}
      (fun w => (treeBlock prog {sl with exits := x} env b).any (·.leaves w)) (exitSummaries sl) A' := by
    intro w _ _ d
    simp only [exitSummaries, LiveSum.ofPlaces_mem, Bool.false_and, Bool.or_false]
    exact (he w d).symm
  intro d
  rw [LiveSum.contains_toList, treeBlock_inputs prog _ env b A' A' _ (fun d => (LiveSum.id_mem A' d).symm) hex,
    treeBlock_exits prog sl env b x]
  exact LiveSum.mem_congr _ h d

/-- Where a `return` goes keeps the same members for agreeing destinations. -/
theorem atReturn_same {sl : Slots} {x : Exits} (he : SameExits sl x) (v : Option Expr) :
    SameMembers (sl.atReturn v) (({sl with exits := x} : Slots).atReturn v) := by
  have hd : SameMembers sl.retDest ({sl with exits := x} : Slots).retDest := by
    unfold Slots.retDest
    split
    · exact he .returned
    · exact SameMembers.refl _
  unfold Slots.atReturn
  split
  · exact hd.filter _
  · exact hd

/-- The value of a `return` depends on which slots are live where it goes,
not on their order. -/
theorem elabReturn_same (ctx : Ctx) {x : Exits} (he : SameExits ctx.sl x) :
    elabReturn (ctx.withExits x) = elabReturn ctx := by
  funext e
  have hk := fun d => (atReturn_same he (some e) d).symm
  have keeps : diff (opKeep ctx e) (({ctx.sl with exits := x} : Slots).atReturn (some e)) =
      diff (opKeep ctx e) (ctx.sl.atReturn (some e)) := SameMembers.diff_right _ hk
  have reads (l : List Place) : l.any (({ctx.sl with exits := x} : Slots).atReturn (some e)).contains =
      l.any (ctx.sl.atReturn (some e)).contains := by
    congr 1; funext d; exact hk d
  have unread : copyUnread (ctx.withExits x) e = copyUnread ctx e := by
    have h := he .returned (.var resultName)
    simp only [Exits.at] at h
    simp only [copyUnread, resultUnread, withExits_sl, h]
    rfl
  have expr := elabExpr_congr (ctx.valueOf e) false e
    (SameMembers.union (SameMembers.refl (diff (diff (opKeep ctx e) (ctx.sl.atReturn (some e))) (moves ctx.sl e))) hk)
  cases e
  case place p =>
    simp only [elabReturn, unread, elabPlace_exits, withExits_sl, SameMembers.diff_right _ hk]
    simp only [show ({ctx.sl with exits := x} : Slots).of p = ctx.sl.of p from rfl, reads]
    rw [elabPlace_congr ctx p hk]
    rfl
  all_goals
    simp only [elabReturn, unread, valueOf_exits, elabExpr_exits, opKeep_exits, withExits_sl, moves_exits, keeps]
    rw [expr]

/-- Where a way goes on to from a cleanup keeps the same members for agreeing destinations. -/
theorem wayDest_same {sl : Slots} {x : Exits} (he : SameExits sl x) (w : Way) :
    SameMembers (sl.wayDest w) (({sl with exits := x} : Slots).wayDest w) := by
  have on : ({sl with exits := x} : Slots).wayOn w = sl.wayOn w := rfl
  unfold Slots.wayDest
  rw [on]
  cases sl.wayOn w with
  | some v => exact he v
  | none => exact SameMembers.refl _

/-- Where an error goes keeps the same members for agreeing destinations. -/
theorem raiseDest_same {sl : Slots} {x : Exits} (he : SameExits sl x) :
    SameMembers sl.raiseDest ({sl with exits := x} : Slots).raiseDest := wayDest_same he .raised

/-- An assignment depends on which slots are live where an error goes, not on
their order. -/
theorem elabAssign_same (ctx : Ctx) {x : Exits} (he : SameExits ctx.sl x) (p : Place) (e : Expr)
    (after : List Place) : elabAssign (ctx.withExits x) p e after = elabAssign ctx p e after := by
  have old : oldKept (ctx.withExits x) p e = oldKept ctx p e := by
    have reads (l : List Place) : l.any (ctx.withExits x).sl.raiseDest.contains = l.any ctx.sl.raiseDest.contains := by
      congr 1; funext d; exact (raiseDest_same he d).symm
    simp only [oldKept, reads]
    rfl
  simp only [elabAssign, elabAssignWith_exits, old]

/-- A statement with no nested block emits the same statements when the
destinations agree. -/
theorem simple_out_exits (ctx : Ctx) {x : Exits} (he : SameExits ctx.sl x) (s : Stmt)
    (hs : match s with | .ifElse .. | .whileLoop .. => False | _ => True) (A : List Place) :
    (elabStmtLive (ctx.withExits x) s A).2 = (elabStmtLive ctx s A).2 := by
  cases s <;> try exact hs.elim
  all_goals simp only [elabStmtLive, elabReturn_same ctx he, valueOf_exits, bound_exits, elabExpr_exits, elabAssign_same ctx he,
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
  case refDecl _ e => rw [elabExpr_congr ctx.bound true e h, dying_congr _ _ _ h, retained_congr _ _ h]
  case expr e => rw [elabExpr_congr ctx _ e h, dying_congr _ _ _ h, retained_congr _ _ h]
  case discard e => rw [elabExpr_congr ctx _ e h, dying_congr _ _ _ h, retained_congr _ _ h]
  case print args => rw [elabPrintArgs_congr ctx args h, dying_congr _ _ _ h, retained_congr _ _ h]

theorem heldBy_armParts (sl : Slots) (x : Exits) (c : Expr) (d D : List Place) :
    heldBy (Slots.armParts {sl with exits := x} c) d D = heldBy (sl.armParts c) d D := rfl

theorem edgesLive_armParts (sl : Slots) (x : Exits) (c : Expr) (l r : List Place) :
    edgesLive (Slots.armParts {sl with exits := x} c) l r = edgesLive (sl.armParts c) l r := rfl

theorem withExits_env (ctx : Ctx) (x : Exits) :
    (ctx.withExits x).env = ctx.env := rfl

/-- Two elaborations of a block that depend only on which slots are live
after it, and agree. -/
def AlikeBlocks (f g : List Place → List Place × List Stmt) : Prop :=
  ∀ B B', SameMembers B B' → SameMembers (f B).1 (g B').1 ∧ (f B).2 = (g B').2

/-- The ways out of a protected body go to the same slots for agreeing destinations. -/
theorem armExits_same {sl : Slots} {x : Exits} (he : SameExits sl x) (c : Expr) {A A' : List Place}
    (h : SameMembers A A') {no no' : List Place → List Place}
    (hn : ∀ B B', SameMembers B B' → SameMembers (no B) (no' B')) :
    AlikeExits (sl.armExits c no A) (({sl with exits := x} : Slots).armExits c no' A') := by
  unfold Slots.armExits
  split
  · rintro (⟨_ | _ | _⟩ | _ | _ | _) <;> exact hn _ _ (wayDest_same he _)
  split
  · rintro (⟨_ | _ | _⟩ | _ | _ | _) <;> first | exact hn _ _ (wayDest_same he _) | exact he .raised
  · split
    · rintro (⟨_ | _ | _⟩ | _ | _ | _)
      · exact he (.exit .breakLoop)
      · exact he (.exit .continueLoop)
      · exact he (.exit .nextCase)
      · exact hn _ _ h
      · exact he .returned
      · exact raiseDest_same he
    · split
      · rintro (⟨_ | _ | _⟩ | _ | _ | _)
        · exact he (.exit .breakLoop)
        · exact he (.exit .continueLoop)
        · exact hn _ _ h
        · exact he .raised
        · exact he .returned
        · exact he .around
      · exact he

/-- What is live once a condition is read agrees when the two ways do. -/
theorem edgesLive_same (sl : Slots) {l l' r r' : List Place} (hl : SameMembers l l')
    (hr : SameMembers r r') : SameMembers (edgesLive sl l r) (edgesLive sl l' r') := by
  unfold edgesLive
  same_members

/-- The slots live once a condition is read do not depend on where the ways out go. -/
theorem edgesLive_exits (sl : Slots) (x : Exits) (l r : List Place) :
    edgesLive {sl with exits := x} l r = edgesLive sl l r := rfl

/-- What dies where the ways out of a test start depends on the members of the
sets of slots, and not on where the ways out go. -/
theorem testDrops_congr (ctx : Ctx) (x : Exits) (c : Expr) {l l' d d' : List Place} (hl : SameMembers l l')
    (hd : SameMembers d d') (f : Place → Bool) :
    drops (testOrder ctx c l) d f = drops (testOrder (ctx.withExits x) c l') d' f := by
  have same : testOrder ctx c l = testOrder (ctx.withExits x) c l' := by
    simp only [testOrder, withExits_sl, uses_exits, hl _]
    rfl
  rw [same, drops_congr _ hd]

/-- A loop and the drops after it depend on the members of the sets of slots they drop. -/
theorem loop_out_congr (ctx : Ctx) (x : Exits) (c : Expr) {o : Expr} {l l' D D' E E' : List Place} {Y : List Stmt}
    (f g : Place → Bool) (hl : SameMembers l l') (h1 : SameMembers D D') (h2 : SameMembers E E') :
    Stmt.whileLoop o (drops (testOrder ctx c l) D f ++ Y) :: drops (testOrder ctx c l) E g =
      Stmt.whileLoop o (drops (testOrder (ctx.withExits x) c l') D' f ++ Y) ::
        drops (testOrder (ctx.withExits x) c l') E' g := by
  rw [testDrops_congr ctx x c hl h1, testDrops_congr ctx x c hl h2]

/-- An `if` completes alike for agreeing blocks and destinations. -/
theorem elabIfWith_same (ctx : Ctx) {x : Exits} (he : SameExits ctx.sl x) (c : Expr) (run : Bool × Bool)
    (ways : List Way) {A A' : List Place} (h : SameMembers A A')
    {yl yl' : Exits → List Place → List Place} {nl nl' : List Place → List Place}
    {yes yes' : Exits → List Place → List Place × List Stmt} {no no' : List Place → List Place × List Stmt}
    (hyl : ∀ y z, AlikeExits y z → ∀ B B', SameMembers B B' → SameMembers (yl y B) (yl' z B'))
    (hnl : ∀ B B', SameMembers B B' → SameMembers (nl B) (nl' B'))
    (hy : ∀ y z, AlikeExits y z → AlikeBlocks (yes y) (yes' z)) (hn : AlikeBlocks no no') :
    SameMembers (elabIfWith ctx c run ways A yl nl yes no).1
        (elabIfWith (ctx.withExits x) c run ways A' yl' nl' yes' no').1 ∧
      (elabIfWith ctx c run ways A yl nl yes no).2 =
        (elabIfWith (ctx.withExits x) c run ways A' yl' nl' yes' no').2 := by
  have hx := armExits_same he c h hnl
  obtain ⟨hn1, hn2⟩ := hn _ _ h
  have hfirst : AlikeBlocks (firstArm c yl yes (ctx.sl.armExits c nl A))
      (firstArm c yl' yes' ((ctx.withExits x).sl.armExits c nl' A')) := by
    intro B B' hB
    simp only [firstArm]
    split
    · exact ⟨hyl _ _ hx _ _ hB, rfl⟩
    · exact hy _ _ hx _ _ hB
  have hend : SameMembers (blockEnd c (no A).1 A) (blockEnd c (no' A').1 A') := by
    unfold blockEnd
    exact SameMembers.ite hn1 h
  obtain ⟨hy1, hy2⟩ := hfirst _ _ hend
  have hr := hx .raised
  simp only [Exits.at] at hr
  have hf2 := (hy _ _ hx _ _ hn1).2
  have hg2 := (hy _ _ hx _ _ hend).2
  have hb := SameMembers.union (SameMembers.runArms_fst run hy1 hn1) (SameMembers.runArms_snd run hy1 hn1)
  have hd := edgesLive_same (ctx.sl.armParts c) (SameMembers.runArms_fst run hy1 hn1) (SameMembers.runArms_snd run hy1 hn1)
  have ways_same (live live' : List Place) (hl : SameMembers live live') (w : Way) :
      atWay ctx (ctx.sl.armExits c nl A) live w =
        atWay (ctx.withExits x) ((ctx.withExits x).sl.armExits c nl' A') live' w := by
    rcases w with k | _ | _ | _
    · rfl
    · exact drops_congr _ (SameMembers.diff hl hr) _
    · exact drops_congr _ (SameMembers.diff (SameMembers.refl _) (hx .returned)) _
    · rfl
  have cleanup (live live' : List Place) (hl : SameMembers live live') :
      elabCleanup ctx ways (ctx.sl.armExits c nl A) live (no A) no =
        elabCleanup (ctx.withExits x) ways ((ctx.withExits x).sl.armExits c nl' A') live'
          (no' A') no' := by
    unfold elabCleanup
    congr 1
    · refine List.map_congr_left fun w _ => ?_
      rw [ways_same live live' hl w, (hn _ _ (wayDest_same he w)).2]
      rfl
    · rw [hn2, show ctx.owned = (ctx.withExits x).owned from rfl,
        drops_congr (ctx.withExits x).owned (SameMembers.diff hr hn1)]
      rfl
  refine ⟨?_, ?_⟩
  · simp only [elabIfWith, withExits_sl, uses_exits, heldBy_armParts] at hy1 hn1 ⊢
    same_members
  · simp only [elabIfWith]
    split
    · next hf =>
      simp only [elabExpr_exits, withExits_sl, uses_exits, edgesLive_armParts] at hf2 cleanup hr hd ⊢
      rw [elabExpr_congr ctx true c hd, hf2, spareFor_congr hr]
      congr 2
      exact cleanup _ _ (SameMembers.union (SameMembers.union (SameMembers.refl _) hb) (SameMembers.refl _))
    · next hf =>
      simp only [elabExpr_exits, withExits_sl, withExits_env, uses_exits, moves_exits, consumedIn_exits,
        edgesLive_armParts] at hg2 hy1 hy2 hb hd ⊢
      rw [elabExpr_congr ctx true c hd, hy2, hn2]
      split
      · rw [hg2]
        congr 1
        · congr 2
          apply drops_congr
          same_members
        · apply drops_congr
          same_members
      · congr 3 <;> apply testDrops_congr <;> same_members

end MojoGrimoire.Elab
