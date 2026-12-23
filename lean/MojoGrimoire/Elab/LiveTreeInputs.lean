import MojoGrimoire.Elab.LiveTree

/-!
The summaries of a body (`MojoGrimoire.Elab.LiveTree`) with their
destinations supplied. A tree does not read where its ways out go
(`treeStmt_exits`), and substituting summaries for the destinations gives
the slots live before a statement whenever each destination it uses has
the right live slots (`treeStmt_inputs`). So the tree finds exactly the
slots that `liveStmt` finds (`treeStmt_mem`), and the block's summary
those of `liveBlock` (`treeBlock_mem`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check LiveSum

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

theorem stmtSum_exits (sl : Slots) (s : Stmt) (x : Exits) :
    stmtSum {sl with exits := x} s = stmtSum sl s := by
  cases s <;> simp only [stmtSum, uses_exits, usesList_exits, indexUses_exits] <;> try rfl
  case decl _ _ init => cases init <;> simp only [declUses, usesOpt, uses_exits] <;> rfl
  case refDecl _ e => cases e <;> simp only [bindUses, uses_exits, indexUses_exits] <;> rfl
  case expr e => cases e <;> simp only [locatedUses, indexUses_exits] <;> rfl
  case ret v => cases v <;> simp only [retUses, usesOpt, uses_exits] <;> rfl

theorem retSum_exits (sl : Slots) (v : Option Expr) (x : Exits) :
    retSum {sl with exits := x} v = retSum sl v := by
  cases v <;> simp only [retSum, retUses, usesOpt, uses_exits] <;> rfl

/-- The arms of an `if` take the destinations of the ways out as the statement does. -/
theorem yesArm_exits (sl : Slots) (c : Expr) (x y : Exits) :
    ({sl with exits := x} : Slots).yesArm c y =
      {sl.yesArm c {} with exits := (({sl with exits := x} : Slots).yesArm c y).exits} := by
  unfold Slots.yesArm; split
  · rfl
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem noArm_exits (sl : Slots) (x : Exits) (c : Expr) :
    ({sl with exits := x} : Slots).noArm c = {sl.noArm c with exits := x} := by
  unfold Slots.noArm; split <;> rfl

mutual
/-- The tree leaves the destinations of the ways out open. -/
theorem treeStmt_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (x : Exits) :
    treeStmt prog {sl with exits := x} env s = treeStmt prog sl env s := by
  cases s
  case ifElse c a b =>
    simp only [treeStmt, uses_exits, noArm_exits, treeBlock_exits]
    rw [yesArm_exits, treeBlock_exits]
    rfl
  all_goals simp only [treeStmt, stmtSum_exits, uses_exits, treeBlock_exits, retSum_exits] <;> rfl
termination_by structural s

theorem treeBlock_exits (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (x : Exits) :
    treeBlock prog {sl with exits := x} env b = treeBlock prog sl env b := by
  cases b <;> simp only [treeBlock, scopeAfter_exits, treeStmt_exits, treeBlock_exits]
termination_by structural b
end

theorem treeBlock_atLoop (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (A X : List Place) :
    treeBlock prog (sl.atLoop A X) env b = treeBlock prog sl env b := treeBlock_exits ..

/-- The tree of a protected body does not read where its ways out go. -/
theorem treeBlock_yesArm (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (b : List Stmt)
    (x : Exits) : treeBlock prog (sl.yesArm c x) env b = treeBlock prog (sl.yesArm c {}) env b := by
  have h := yesArm_exits sl c sl.exits x
  rw [show ({sl with exits := sl.exits} : Slots) = sl from rfl] at h
  rw [h, treeBlock_exits]

/-- The slots before a loop, with both exits bound on each iteration. -/
theorem loop_live (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (body : List Stmt) (A : List Place) :
    liveStmt prog sl env (.whileLoop c body) A =
      (let step := fun X => liveBlock prog (sl.atLoop A X) env body X
       let start := union (uses sl c) A
       let held := heldBy sl (union (diff (union start (step start)) (step start))
         (diff (union start (step start)) A)) []
       union (union start held) (step (union start held))) := by
  simp only [liveStmt]
  split
  · next h => rw [h]; simp [union]
  · rfl

/-- The inputs agree with the slots in scope at each way out that `leaves`
holds of and that reads them (`Slots.jumps`). -/
def ExitInputs (sl : Slots) (leaves : Way → Bool) (i : Inputs) (A : List Place) : Prop :=
  ∀ w, leaves w = true → sl.jumps w = true → ∀ d, (sl.exits.at w).contains d = (i (.out w)).mem A d

theorem ExitInputs.weaken {sl : Slots} {f g : Way → Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl f i A) (le : ∀ w, g w = true → f w = true) : ExitInputs sl g i A :=
  fun w hw => h w (le w hw)

/-- The second block of an `if` sees the exits of the statement. -/
theorem ExitInputs.noArm {sl : Slots} {f : Way → Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl f i A) (c : Expr) : ExitInputs (sl.noArm c) f i A := by
  unfold Slots.noArm
  split
  · intro w hw hj
    refine h w hw ?_
    rcases w with _ | _ | _ | _ <;> simp_all [Slots.jumps]
  · exact h

/-- The summary for a way that goes on from a cleanup finds the slots live where it goes. -/
theorem wayInput_mem {sl : Slots} {i : Inputs} {A : List Place} (w : Way)
    (hw : ∀ v, sl.wayOn w = some v → ∀ d, (sl.exits.at v).contains d = (i (.out v)).mem A d) (d : Place) :
    (sl.wayDest w).contains d = (wayInput sl i w).mem A d := by
  unfold Slots.wayDest wayInput
  cases h : sl.wayOn w with
  | some v => exact hw v h d
  | none => simp [ofPlaces_mem]

/-- The first block of an `if` sees each way out go where the inputs say,
when its second block has the summaries `tb`. -/
theorem ExitInputs.yesArm {sl : Slots} {c : Expr} {f g : Way → Bool} {i : Inputs} {A X : List Place}
    {tb : List LiveTree} {no : List Place → List Place} (h : ExitInputs sl g i A)
    (le : ∀ w v, f w = true → wayPast sl c w = some v → g v = true)
    (hx : ∀ d, X.contains d = (i .next).mem A d)
    (hb : ∀ Y S, (∀ d, Y.contains d = LiveSum.mem S A d) →
      ∀ d, (no Y).contains d = (blockSum tb (before S i)).mem A d) :
    ExitInputs (sl.yesArm c (sl.armExits c no X)) f (armInputs c (armSums sl c tb i) i) A := by
  intro w hw hj d
  by_cases hf : (c == .call "$finally" []) = true
  · have through := hb _ _ (wayInput_mem w fun v hv => h v (le w v hw (by simp [wayPast, hf, hv])) (wayOn_jumps hv)) d
    simp only [armInputs, armSums, hf, Bool.true_or, ↓reduceIte, WaySums.of_at]
    simp only [Slots.yesArm, Slots.armExits, hf, ↓reduceIte]
    rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> exact through
  · simp only [Bool.not_eq_true] at hf
    by_cases hl : (c == .call "$leaving" []) = true
    · have ht : (c == .call "$try" []) = false := by rw [(Expr.beq_iff _ _).mp hl]; decide
      have hc : (c == casesHead) = false := head_ne hl (by decide)
      by_cases hr : w = .raised
      · subst hr
        have := h .raised (le _ _ hw (by simp [wayPast, hf, ht, hc]))
        simp only [Slots.yesArm, Slots.armExits, hf, hl, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        simp only [armInputs, hf, ht, hc, Bool.or_false, Bool.false_and, bne_self_eq_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        exact this hj d
      · have hr' : (w != Way.raised) = true := by simpa using hr
        have through := hb _ _ (wayInput_mem w fun v hv =>
          h v (le w v hw (by simp [wayPast, hl, hr', hv])) (wayOn_jumps hv)) d
        simp only [armInputs, armSums, hl, hr', Bool.and_self, Bool.or_true, Bool.true_or, ↓reduceIte, WaySums.of_at]
        simp only [Slots.yesArm, Slots.armExits, hf, hl, Bool.false_eq_true, ↓reduceIte]
        rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> first | exact absurd rfl hr | exact through
    simp only [Bool.not_eq_true] at hl
    by_cases ht : (c == .call "$try" []) = true
    · have hc : (c == casesHead) = false := head_ne ht (by decide)
      by_cases hr : w = .raised
      · subst hr
        have hn : before (i .next) i = i := by funext t; cases t <;> rfl
        have hd := hb X _ hx d
        rw [hn] at hd
        simp only [armInputs, armSums, hf, hl, ht, WaySums.of_at, Slots.yesArm, Slots.armExits, Exits.at,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or, Bool.or_self]
        exact hd
      · by_cases ha : w = .around
        · subst ha
          have hd := wayInput_mem (i := i) (A := A) .raised (fun v hv =>
            h v (le .around v hw (by simp [wayPast, hf, hl, ht, hv])) (wayOn_jumps hv)) d
          simp only [armInputs, armSums, hf, hl, ht, hc, WaySums.of_at, Slots.yesArm, Slots.armExits, Exits.at,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_or, Bool.or_self]
          exact hd
        · have hr' : (w == Way.raised) = false := by simpa using hr
          have ha' : (w == Way.around) = false := by simpa using ha
          simp only [Slots.yesArm, hf, hl, ht, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          simp only [armInputs, hf, hl, hc, hr', ha', Bool.or_self, Bool.and_false, Bool.false_and]
          have := h w (le w w hw (by simp [wayPast, hf, hl, hc, hr', ha']))
          rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> first | exact absurd rfl hr | exact absurd rfl ha | exact this hj d
    · simp only [Bool.not_eq_true] at ht
      by_cases hc : (c == casesHead) = true
      · by_cases hn : w = .exit .nextCase
        · subst hn
          have hs : (c == .call "$success" []) = false := head_ne hc (by decide)
          have hd := hb X _ hx d
          rw [show before (i .next) i = i by funext t; cases t <;> rfl] at hd
          simp only [armInputs, armSums, hf, hl, ht, hs, hc, WaySums.of_at, Slots.yesArm, Slots.armExits, Exits.at,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.or_self,
            Bool.false_and]
          exact hd
        · have hn' : (w == Way.exit .nextCase) = false := by simpa using hn
          simp only [Slots.yesArm, hf, hl, ht, hc, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          simp only [armInputs, hf, hl, ht, hn', Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte]
          have := h w (le w w hw (by simp [wayPast, hf, hl, ht, hn']))
          rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> first | exact absurd rfl hn | exact this hj d
      · simp only [Bool.not_eq_true] at hc
        simp only [Slots.yesArm, hf, hl, ht, hc, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        simp only [armInputs, hf, hl, ht, hc, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact h w (le w w hw (by simp [wayPast, hf, hl, ht, hc])) hj d

/-- Closing a summary that reads no way out keeps what it finds. -/
theorem closing_mem {ws : List Way} {f : Inputs → LiveSum} {i : Inputs} {A X L : List Place} {q : Place}
    (hx : ∀ d, X.contains d = (i .next).mem A d)
    (h : ∀ (j : Inputs) (B : List Place), (∀ d, X.contains d = (j .next).mem B d) →
      (ws = [] ∨ (j = i ∧ B = A)) → L.contains q = (f j).mem B q) :
    L.contains q = ((closing ws f).at i).mem A q := by
  unfold closing
  split
  · next he =>
    simp only [NodeSum.at, Thunk.get, comp_mem]
    rw [h (fun _ => LiveSum.id) X (fun d => (id_mem X d).symm) (.inl (List.isEmpty_iff.mp he))]
    exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  · exact h i A hx (.inr ⟨rfl, rfl⟩)

mutual
/-- A statement's summary with all its inputs substituted. -/
theorem treeStmt_inputs (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (he : ExitInputs sl (fun w => (treeStmt prog sl env s).leaves w) i A) (q : Place) :
    (liveStmt prog sl env s X).contains q = ((treeStmt prog sl env s).apply i).mem A q := by
  match s with
  | .loopExit k =>
    simp only [liveStmt, treeStmt, LiveTree.apply, Thunk.get, comp_mem, id_mem, contains_toList]
    exact he (.exit k) (by simp [treeStmt, LiveTree.leaves]) rfl q
  | .ifElse c a b =>
    simp only [treeStmt, LiveTree.apply]
    refine closing_mem hx fun j B hj how => ?_
    have he : ExitInputs sl (fun w => (treeStmt prog sl env (.ifElse c a b)).leaves w) j B := by
      rcases how with none | ⟨rfl, rfl⟩
      · intro w hw
        simp only [treeStmt, LiveTree.leaves_node, none, List.contains_nil, Bool.false_eq_true] at hw
      · exact he
    simp only [treeStmt, LiveTree.leaves_node, armWays_contains] at he
    have hb (Y : List Place) (S : LiveSum) (hY : ∀ d, Y.contains d = S.mem B d) (d : Place) :
        (liveBlock prog (sl.noArm c) env b Y).contains d =
          (blockSum (treeBlock prog (sl.noArm c) env b) (before S j)).mem B d :=
      treeBlock_inputs prog (sl.noArm c) env b B Y (before S j) hY
        ((he.weaken fun w hw => by simp [hw]).noArm c) d
    have hn : before (j .next) j = j := by funext t; cases t <;> rfl
    have hno := hb X _ hj
    rw [hn] at hno
    have hf : (armSums sl c (treeBlock prog (sl.noArm c) env b) j).fallen.get =
        blockSum (treeBlock prog (sl.noArm c) env b) j := by unfold armSums; split <;> rfl
    rw [← hf] at hno
    have hy := treeBlock_inputs prog (sl.yesArm c (sl.armExits c (liveBlock prog (sl.noArm c) env b) X))
      env a B (blockEnd c (liveBlock prog (sl.noArm c) env b X) X)
      (armInputs c (armSums sl c (treeBlock prog (sl.noArm c) env b) j) j) (fun d => by
        simp only [armInputs, blockEnd]
        split
        · exact hno d
        · exact hj d) (by
        simp only [treeBlock_yesArm prog sl env c a (sl.armExits ..)]
        exact he.yesArm (fun w v hw hp => by
          have : (Way.all.any fun w => (treeBlock prog (sl.yesArm c {}) env a).any (·.leaves w) &&
              wayPast sl c w == some v) = true := List.any_eq_true.mpr ⟨w, Way.mem_all w, by simp [hw, hp]⟩
          simp only [this, Bool.true_or]) hj hb)
    rw [treeBlock_yesArm prog sl env c a (sl.armExits ..)] at hy
    simp only [liveStmt]
    exact armsSum_mem (sl.armParts c) _ _ _ _ hy hno q
  | .whileLoop c body =>
    rw [loop_live]
    simp only [treeStmt, LiveTree.apply]
    refine closing_mem hx fun j B hj how => ?_
    have he : ExitInputs sl (fun w => (treeStmt prog sl env (.whileLoop c body)).leaves w) j B := by
      rcases how with none | ⟨rfl, rfl⟩
      · intro w hw
        simp only [treeStmt, LiveTree.leaves_node, none, List.contains_nil, Bool.false_eq_true] at hw
      · exact he
    simp only [treeStmt, LiveTree.leaves_node, loopWays_contains] at he
    refine loopSum_mem sl _ (blockSum (treeBlock prog sl env body))
      (fun Y => liveBlock prog (sl.atLoop X Y) env body Y) B X j hj ?_ q
    intro Y S hY d
    rw [← treeBlock_atLoop prog sl env body X Y]
    apply treeBlock_inputs prog _ env body B Y (atLoop S j) hY
    rw [treeBlock_atLoop]
    intro w hw hjump d
    rcases w with ⟨_ | _ | _⟩ | _ | _ | _
    · exact hj d
    · exact hY d
    · exact he (.exit .nextCase) (by simp [hw]) hjump d
    · exact he .raised (by simp [hw]) hjump d
    · exact he .returned (by simp [hw]) hjump d
    · exact he .around (by simp [hw]) hjump d
  | .expr e =>
    by_cases hj : jumpsOut sl (.expr e) = true
    · simp only [jumpsOut, Bool.and_eq_true, Option.isSome_iff_exists] at hj
      obtain ⟨hc, w, hw⟩ := hj
      have hd := he w (by simp [treeStmt, hc, hw, LiveTree.leaves]) (wayOn_jumps hw)
      cases e
      case call f args =>
        simp only [liveStmt, hc, hw, Slots.raiseDest, Slots.wayDest, ↓reduceIte, treeStmt, LiveTree.apply, Thunk.get,
          comp_mem]
        rw [simple_plain]
        exact mem_congr _ (fun d => by rw [contains_toList]; exact hd d) q
      all_goals simp [raiseCall] at hc
    · have hr := Bool.eq_false_iff.mpr hj
      rw [stmtSum_mem _ _ _ _ (by trivial) hr]
      have ht : treeStmt prog sl env (.expr e) = .step .next ⟨fun _ => stmtSum sl (.expr e)⟩ := by
        simp only [jumpsOut] at hr
        simp only [treeStmt]
        split
        · next h1 h2 => simp [h1, h2] at hr
        · rfl
      simp only [ht, LiveTree.apply, Thunk.get, comp_mem]
      exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  | .ret v =>
    cases hj : sl.returning
    · rw [stmtSum_mem prog sl env (.ret v) (by trivial) hj]
      simp only [treeStmt, hj, Bool.false_eq_true, ↓reduceIte, LiveTree.apply, Thunk.get, comp_mem]
      exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
    · have hd := he .returned (by simp [treeStmt, hj, LiveTree.leaves]) hj
      have same : liveStmt prog sl env (.ret v) X = liveStmt prog sl env (.ret v) sl.exits.returned := by
        simp only [liveStmt]
      rw [same, retSum_mem prog sl env v hj]
      simp only [treeStmt, hj, ↓reduceIte, LiveTree.apply, Thunk.get, comp_mem]
      exact mem_congr _ (fun d => by rw [contains_toList, ← hd]; rfl) q
  | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl .. | .assign ..
  | .discard _ | .print _ =>
    rw [stmtSum_mem _ _ _ _ (by trivial) rfl]
    simp only [treeStmt, LiveTree.apply, Thunk.get, comp_mem]
    exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
termination_by structural s

/-- The slots live before a block after substituting its inputs. -/
theorem treeBlock_inputs (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (he : ExitInputs sl (fun w => (treeBlock prog sl env b).any (·.leaves w)) i A) (q : Place) :
    (liveBlock prog sl env b X).contains q = (blockSum (treeBlock prog sl env b) i).mem A q := by
  match b with
  | [] => exact hx q
  | s :: rest =>
    simp only [liveBlock, treeBlock, blockSum]
    apply treeStmt_inputs
    · intro d
      apply treeBlock_inputs _ _ _ rest A X i hx
      intro w hw hj
      have hj' : sl.jumps w = true := by
        rw [← hj]; unfold Slots.jumps; rw [scopeAfter_keeps_raising, scopeAfter_keeps_returning]
      rw [scopeAfter_keeps_exits]
      exact he w (by simp [treeBlock, hw]) hj'
    · exact he.weaken fun w hw => by simp [treeBlock, hw]
termination_by structural b
end

/-- Bind a statement's ways out to the actual live slots in scope. -/
def exitSummaries (sl : Slots) : Inputs
  | .next => LiveSum.id
  | .out w => ofPlaces (sl.exits.at w) false

theorem exitSummaries_ok (sl : Slots) (f : Way → Bool) (A : List Place) :
    ExitInputs sl f (exitSummaries sl) A :=
  fun _ _ _ _ => by simp [exitSummaries, ofPlaces_mem]

/-- Every statement's summary finds precisely its live slots. -/
theorem treeStmt_mem (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (A : List Place) (q : Place) :
    (liveStmt prog sl env s A).contains q =
      ((treeStmt prog sl env s).apply (exitSummaries sl)).mem A q :=
  treeStmt_inputs prog sl env s A A (exitSummaries sl) (fun d => (id_mem A d).symm) (exitSummaries_ok sl _ A) q

/-- Every block's summary finds precisely its live slots. -/
theorem treeBlock_mem (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (A : List Place) (q : Place) :
    (liveBlock prog sl env b A).contains q =
      (blockSum (treeBlock prog sl env b) (exitSummaries sl)).mem A q :=
  treeBlock_inputs prog sl env b A A (exitSummaries sl) (fun d => (id_mem A d).symm) (exitSummaries_ok sl _ A) q

/-- The summaries of the blocks of an `if` or a loop at the root. -/
def LiveTree.kids : LiveTree → List LiveTree × List LiveTree
  | .node _ _ a b => (a, b)
  | .step .. => ([], [])

/-- Liveness depends only on the membership of the slots live after the statement. -/
theorem liveStmt_congr (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (liveStmt prog sl env s A) (liveStmt prog sl env s A') := fun d => by
  rw [treeStmt_mem, treeStmt_mem]; exact mem_congr _ h d

end MojoGrimoire.Elab
