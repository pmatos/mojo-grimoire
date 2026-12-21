import MojoGrimoire.Elab.LiveTree

/-!
The summaries of a body (`MojoGrimoire.Elab.LiveTree`) with their
destinations supplied. A tree does not read where its exits go
(`treeStmt_exits`), and substituting summaries for the destinations gives
the slots live before a statement whenever each destination it uses has
the right live slots (`treeStmt_inputs`). So the tree finds exactly the
slots that `liveStmt` finds (`treeStmt_mem`), and the block's summary
those of `liveBlock` (`treeBlock_mem`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check LiveSum

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

theorem stmtSum_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (x : Exits) :
    stmtSum prog {sl with exits := x} env s = stmtSum prog sl env s := by
  cases s <;> simp only [stmtSum, uses_exits, usesList_exits, indexUses_exits] <;> try rfl
  case decl _ _ init => cases init <;> simp only [usesOpt, uses_exits] <;> rfl
  case refDecl _ e => cases e <;> simp only [bindUses, uses_exits, indexUses_exits] <;> rfl
  case expr e => cases e <;> simp only [locatedUses, indexUses_exits] <;> rfl
  case ret v => cases v <;> simp only [liveStmt, retUses, usesOpt, uses_exits] <;> rfl

/-- The arms of an `if` take the destinations of exits as the statement does. -/
theorem yesArm_exits (sl : Slots) (x : Exits) (c : Expr) (D : List Place) :
    ({sl with exits := x} : Slots).yesArm c D =
      {sl.yesArm c D with exits := if guardsBody c then {x with raised := D} else x} := by
  unfold Slots.yesArm; split <;> rfl

theorem noArm_exits (sl : Slots) (x : Exits) (c : Expr) :
    ({sl with exits := x} : Slots).noArm c = {sl.noArm c with exits := x} := by
  unfold Slots.noArm; split <;> rfl

theorem inLoop_exits (sl : Slots) (x : Exits) :
    ({sl with exits := x} : Slots).inLoop = {sl.inLoop with exits := x} := by
  unfold Slots.inLoop; split <;> rfl

mutual
/-- The tree leaves the destinations of exits open. -/
theorem treeStmt_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (x : Exits) :
    treeStmt prog {sl with exits := x} env s = treeStmt prog sl env s := by
  cases s <;> simp only [treeStmt, stmtSum_exits, uses_exits, treeBlock_exits, yesArm_exits,
    noArm_exits, inLoop_exits] <;> rfl
termination_by structural s

theorem treeBlock_exits (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (x : Exits) :
    treeBlock prog {sl with exits := x} env b = treeBlock prog sl env b := by
  cases b <;> simp only [treeBlock, scopeAfter_exits, treeStmt_exits, treeBlock_exits]
termination_by structural b
end

theorem treeBlock_atLoop (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (A X : List Place) :
    treeBlock prog (sl.atLoop b A X) env b = treeBlock prog sl env b := by
  unfold Slots.atLoop
  split
  · exact treeBlock_exits ..
  · rfl

/-- The tree of a protected body does not read where its errors go. -/
theorem treeBlock_yesArm (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (b : List Stmt)
    (D D' : List Place) : treeBlock prog (sl.yesArm c D) env b = treeBlock prog (sl.yesArm c D') env b := by
  unfold Slots.yesArm
  split
  · rw [show ({sl with raising := .jump, exits := {sl.exits with raised := D}} : Slots) =
      {({sl with raising := .jump, exits := {sl.exits with raised := D'}} : Slots) with
        exits := {sl.exits with raised := D}} from rfl, treeBlock_exits]
  · rfl

/-- In a loop's body, the error of a `raise` never jumps. -/
theorem inLoop_raising (sl : Slots) : sl.inLoop.raising ≠ .jump := by
  unfold Slots.inLoop
  split
  · simp
  · next h => simpa using h

theorem atLoop_raising (sl : Slots) (b : List Stmt) (A X : List Place) :
    (sl.atLoop b A X).raising = sl.raising := by
  unfold Slots.atLoop; split <;> rfl

/-- The slots before a loop, with both exits bound on each iteration. -/
theorem loop_live (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (body : List Stmt) (A : List Place) :
    liveStmt prog sl env (.whileLoop c body) A =
      (let step := fun X => liveBlock prog (sl.inLoop.atLoop body A X) env body X
       let start := union (uses sl c) A
       let held := heldBy sl (union (diff (union start (step start)) (step start))
         (diff (union start (step start)) A)) []
       union (union start held) (step (union start held))) := by
  simp only [liveStmt]
  split
  · next h => rw [h]; simp [union]
  · rfl

/-- The exit atoms agree with the slots in scope wherever an exit of the
surrounding loop occurs, and the atom of a `raise` with the slots where its
error goes wherever one jumps to a handler. -/
def ExitInputs (sl : Slots) (has hasR : Bool) (i : Inputs) (A : List Place) : Prop :=
  (has = true → (∀ d, sl.exits.brk.contains d = (i (.exit .breakLoop)).mem A d) ∧
    (∀ d, sl.exits.cont.contains d = (i (.exit .continueLoop)).mem A d)) ∧
  (hasR = true → sl.raising = .jump → ∀ d, sl.exits.raised.contains d = (i .raised).mem A d)

theorem ExitInputs.weaken {sl : Slots} {a b r r' : Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl a r i A) (f : b = true → a = true) (g : r' = true → r = true) :
    ExitInputs sl b r' i A := ⟨fun hb => h.1 (f hb), fun hr => h.2 (g hr)⟩

/-- The second block of an `if` sees the exits of the statement. -/
theorem ExitInputs.noArm {sl : Slots} {a r : Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl a r i A) (c : Expr) : ExitInputs (sl.noArm c) a r i A := by
  unfold Slots.noArm
  split
  · exact ⟨h.1, fun _ hj => by simp at hj⟩
  · exact h

/-- The first block of an `if`: in a protected body, the error of a `raise`
goes to the slots `D`, which the summary `Sd` gives. -/
theorem ExitInputs.yesArm {sl : Slots} {c : Expr} {a r : Bool} {i : Inputs} {A D : List Place}
    {Sd : LiveSum} (h : ExitInputs sl a (!guardsBody c && r) i A)
    (hd : guardsBody c = true → r = true → ∀ d, D.contains d = Sd.mem A d) :
    ExitInputs (sl.yesArm c D) a r (if guardsBody c then guarding Sd i else i) A := by
  unfold Slots.yesArm
  split
  · next hg =>
    exact ⟨fun ha => h.1 ha, fun hr _ d => hd hg hr d⟩
  · next hg =>
    simp only [Bool.not_eq_true] at hg
    exact ⟨h.1, fun hr => h.2 (by simp [hg, hr])⟩

mutual
/-- A statement's summary with all its inputs substituted. -/
theorem treeStmt_inputs (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (he : ExitInputs sl (Stmt.ownExits s) (treeStmt prog sl env s).hasRaise i A) (q : Place) :
    (liveStmt prog sl env s X).contains q = ((treeStmt prog sl env s).apply i).mem A q := by
  match s with
  | .loopExit k =>
    cases k
    · exact (he.1 rfl).1 q
    · exact (he.1 rfl).2 q
  | .ifElse c a b =>
    have arms : ∀ (i : Inputs) (A : List Place) (hx : ∀ d, X.contains d = (i .next).mem A d)
        (he : ExitInputs sl (Stmt.ownExits (.ifElse c a b)) (treeStmt prog sl env (.ifElse c a b)).hasRaise i A),
        (liveStmt prog sl env (.ifElse c a b) X).contains q =
          (let arms := runArms (armsRun prog c a) (blockSum (treeBlock prog (sl.yesArm c []) env a)
            (armInputs sl c (treeBlock prog (sl.noArm c) env b) i))
            (blockSum (treeBlock prog (sl.noArm c) env b) i)
          ifSum sl (uses sl c) arms.1 arms.2).mem A q := by
      intro i A hx he
      simp only [treeStmt, LiveTree.hasRaise] at he
      have hbE : ExitInputs (sl.noArm c) (blockOwnExits b)
          ((treeBlock prog (sl.noArm c) env b).any LiveTree.hasRaise) i A :=
        (he.weaken (fun hb => by simp [Stmt.ownExits, hb]) (fun hr => by simp [hr])).noArm c
      have hb := treeBlock_inputs prog (sl.noArm c) env b A X i hx hbE
      simp only [liveStmt]
      rw [← treeBlock_yesArm prog sl env c a (if c == .call "$finally" [] then
        liveBlock prog (sl.noArm c) env b (sl.raiseDest X) else union (liveBlock prog (sl.noArm c) env b X) X) []]
      refine (fun hy => ?_) (treeBlock_inputs prog (sl.yesArm c (if c == .call "$finally" [] then
        liveBlock prog (sl.noArm c) env b (sl.raiseDest X) else union (liveBlock prog (sl.noArm c) env b X) X))
        env a A X (armInputs sl c (treeBlock prog (sl.noArm c) env b) i) (by
          intro d; unfold armInputs; split <;> exact hx d)
        (ExitInputs.yesArm (he.weaken (fun ha => by simp [Stmt.ownExits, ha])
          (fun hr => by
            simp only [Bool.and_eq_true] at hr
            rw [treeBlock_yesArm prog sl env c a _ []] at hr
            simp [hr])) ?_))
      · refine ifSum_mem sl _ _ _ (fun d => ?_) (fun d => ?_) q <;> simp only [runArms] <;> split <;>
          first | exact hy d | exact hb d
      intro _ hr d
      rw [treeBlock_yesArm prog sl env c a _ []] at hr
      unfold destSum
      split
      · next hf =>
        refine treeBlock_inputs prog (sl.noArm c) env b A _ _ (fun d => ?_) ?_ d
        · rcases hj : sl.raising with _ | _ | _
          · simp [Slots.raiseDest, errInputs, hj, ofPlaces_mem]
          · simp only [Slots.raiseDest, errInputs, hj]
            exact he.2 (by simp [hf, hj, hr]) hj d
          · simp only [Slots.raiseDest, errInputs, hj]
            exact hx d
        · exact ⟨fun ha => hbE.1 ha, fun hr' hj d => hbE.2 hr' hj d⟩
      · next hf =>
        simp only [contains_union, orSum_mem, hb, hx]
    simp only [treeStmt, LiveTree.apply, branchSum]
    split
    · exact arms i A hx he
    · next no =>
      have free := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr no)
      have hd : ∀ d, X.contains d = LiveSum.id.mem X d := fun d => (id_mem X d).symm
      simp only [Thunk.get, comp_mem]
      refine Eq.trans (arms (fun _ => LiveSum.id) X hd ⟨fun ha => ?_, fun hr => ?_⟩) ?_
      · simp only [Stmt.ownExits, ← treeBlock_hasExit prog (sl.yesArm c []) env a,
          ← treeBlock_hasExit prog (sl.noArm c) env b] at ha
        simp [ha] at free
      · simp only [treeStmt, LiveTree.hasRaise] at hr
        simp [hr] at free
      · exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  | .whileLoop c body =>
    rw [loop_live]
    simp only [treeStmt, LiveTree.apply, Thunk.get, comp_mem]
    refine Eq.trans (loopSum_mem sl _ (blockSum (treeBlock prog sl.inLoop env body))
      (fun Y => liveBlock prog (sl.inLoop.atLoop body X Y) env body Y) X ?_ q) ?_
    · intro Y S hY d
      rw [← treeBlock_atLoop prog sl.inLoop env body X Y]
      apply treeBlock_inputs prog _ env body X Y (atLoop S) hY
      refine ⟨fun h => ?_, fun _ hj => absurd (atLoop_raising .. ▸ hj) (inLoop_raising sl)⟩
      simp only [Slots.atLoop, h, ↓reduceIte, atLoop, id_mem]
      exact ⟨fun _ => trivial, hY⟩
    · exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  | .expr e =>
    by_cases hj : raiseJumps sl (.expr e) = true
    · simp only [raiseJumps, Bool.and_eq_true, beq_iff_eq] at hj
      have hd := (he.2 (by simp [treeStmt, hj, LiveTree.hasRaise]) hj.2)
      cases e
      case call f args =>
        simp only [liveStmt, hj, Slots.raiseDest, ↓reduceIte, treeStmt, LiveTree.apply, Thunk.get,
          Bool.and_self, beq_self_eq_true, comp_mem]
        rw [simple_plain]
        exact mem_congr _ (fun d => by rw [hd, contains_toList]) q
      all_goals simp [raiseCall] at hj
    · have hr := Bool.eq_false_iff.mpr hj
      rw [stmtSum_mem _ _ _ _ (by trivial) hr]
      simp only [raiseJumps] at hr
      simp only [treeStmt, hr, Bool.false_eq_true, ↓reduceIte, LiveTree.apply, Thunk.get, comp_mem]
      exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  | .ret _ | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl .. | .assign ..
  | .discard _ | .print _ =>
    rw [stmtSum_mem _ _ _ _ (by trivial) rfl]
    simp only [treeStmt, LiveTree.apply, Thunk.get, comp_mem]
    exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
termination_by structural s

/-- The slots live before a block after substituting its inputs. -/
theorem treeBlock_inputs (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (he : ExitInputs sl (blockOwnExits b) ((treeBlock prog sl env b).any LiveTree.hasRaise) i A) (q : Place) :
    (liveBlock prog sl env b X).contains q = (blockSum (treeBlock prog sl env b) i).mem A q := by
  match b with
  | [] => exact hx q
  | s :: rest =>
    simp only [liveBlock, treeBlock, blockSum]
    apply treeStmt_inputs
    · intro d
      apply treeBlock_inputs _ _ _ rest A X i hx
      unfold ExitInputs
      rw [scopeAfter_keeps_exits, scopeAfter_keeps_raising]
      exact (he.weaken (fun hr => by simp [blockOwnExits, hr])
        (fun hr => by simp [treeBlock, hr])).imp id id
    · exact he.weaken (fun hs => by simp [blockOwnExits, hs]) (fun hs => by simp [treeBlock, hs])
termination_by structural b
end

/-- Bind a statement's exits to the actual live slots in scope. -/
def exitSummaries (sl : Slots) : Inputs
  | .next => LiveSum.id
  | .exit .breakLoop => ofPlaces sl.exits.brk false
  | .exit .continueLoop => ofPlaces sl.exits.cont false
  | .raised => ofPlaces sl.exits.raised false

theorem exitSummaries_ok (sl : Slots) (a r : Bool) (A : List Place) :
    ExitInputs sl a r (exitSummaries sl) A :=
  ⟨fun _ => by simp [exitSummaries, ofPlaces_mem], fun _ _ => by simp [exitSummaries, ofPlaces_mem]⟩

/-- Every statement's summary finds precisely its live slots. -/
theorem treeStmt_mem (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (A : List Place) (q : Place) :
    (liveStmt prog sl env s A).contains q =
      ((treeStmt prog sl env s).apply (exitSummaries sl)).mem A q :=
  treeStmt_inputs prog sl env s A A (exitSummaries sl) (fun d => (id_mem A d).symm) (exitSummaries_ok sl _ _ A) q

/-- Every block's summary finds precisely its live slots. -/
theorem treeBlock_mem (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (A : List Place) (q : Place) :
    (liveBlock prog sl env b A).contains q =
      (blockSum (treeBlock prog sl env b) (exitSummaries sl)).mem A q :=
  treeBlock_inputs prog sl env b A A (exitSummaries sl) (fun d => (id_mem A d).symm) (exitSummaries_ok sl _ _ A) q

theorem treeLoop_mem (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (b : List Stmt)
    (A : List Place) (q : Place) :
    (liveStmt prog sl env (.whileLoop c b) A).contains q =
      (treeStmt prog sl env (.whileLoop c b)).sum.mem A q := by
  rw [treeStmt_mem]
  simp only [treeStmt, LiveTree.apply, LiveTree.sum, comp_mem, exitSummaries]
  exact mem_congr _ (fun d => by rw [contains_toList, id_mem]) q

/-- The summaries of the blocks of an `if` or a loop at the root. -/
def LiveTree.kids : LiveTree → List LiveTree × List LiveTree
  | .branch _ _ _ a b => (a, b)
  | .loop _ b => (b, [])
  | .leaf _ | .jump _ | .raise _ => ([], [])

/-- Liveness depends only on the membership of the slots live after the statement. -/
theorem liveStmt_congr (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (liveStmt prog sl env s A) (liveStmt prog sl env s A') := fun d => by
  rw [treeStmt_mem, treeStmt_mem]; exact mem_congr _ h d

end MojoGrimoire.Elab
