import MojoGrimoire.Elab.ExitSlots
import MojoGrimoire.Elab.LiveSummaryStmt

/-!
The summaries of liveness of a whole body, built once
(`MojoGrimoire.Elab.LiveSummary`). A tree holds the summary of each
statement and, for an `if` or a loop, the trees of its blocks, so that
elaboration reads the slots live before a loop from its summary instead of
walking its body again at each enclosing loop, which made nested loops
quadratic (#811). Every statement has a summary, including `break` and
`continue` (#990). It finds exactly the slots that `liveStmt` finds
(`treeStmt_mem`), and the block's summary those of `liveBlock`
(`treeBlock_mem`). Membership depends only on the slots live at the
three destinations, regardless of their order.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check LiveSum

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- Two lists with the same members. -/
def SameMembers (a b : List Place) : Prop := ∀ d, a.contains d = b.contains d

namespace SameMembers

/-- A list has its own members. -/
theorem refl (a : List Place) : SameMembers a a := fun _ => rfl

/-- Unions of lists with the same members have the same members. -/
theorem union {a a' b b' : List Place} (ha : SameMembers a a') (hb : SameMembers b b') :
    SameMembers (Check.union a b) (Check.union a' b') := fun d => by
  rw [contains_union, contains_union, ha, hb]

/-- A difference depends on the members of the list it takes away. -/
theorem diff_right (a : List Place) {b b' : List Place} (hb : SameMembers b b') : diff a b = diff a b' := by
  unfold diff; exact List.filter_congr fun x _ => by rw [hb]

/-- Differences of lists with the same members have the same members. -/
theorem diff {a a' b b' : List Place} (ha : SameMembers a a') (hb : SameMembers b b') :
    SameMembers (Elab.diff a b) (Elab.diff a' b') := fun d => by
  rw [contains_diff, contains_diff, ha, hb]

/-- Filters of lists with the same members have the same members. -/
theorem filter {a a' : List Place} (ha : SameMembers a a') (f : Place → Bool) :
    SameMembers (a.filter f) (a'.filter f) := fun d => by
  apply Bool.eq_iff_iff.mpr
  have h' : d ∈ a ↔ d ∈ a' := by rw [← List.contains_iff_mem, ha, List.contains_iff_mem]
  simp [List.mem_filter, h']

/-- Concatenations of lists with the same members have the same members. -/
theorem append {a a' b b' : List Place} (ha : SameMembers a a') (hb : SameMembers b b') :
    SameMembers (a ++ b) (a' ++ b') := fun d => by
  simp only [List.contains_append, ha d, hb d]

/-- The parts that dying slots with the same members hold are the same. -/
theorem heldBy (sl : Slots) {d d' : List Place} (h : SameMembers d d') (D : List Place) :
    SameMembers (Elab.heldBy sl d D) (Elab.heldBy sl d' D) := by
  have e : Elab.heldBy sl d D = Elab.heldBy sl d' D := by
    simp only [Elab.heldBy]; exact List.filter_congr fun x _ => by rw [any_congr_contains h]
  rw [e]; exact refl _

end SameMembers

/-- A union with nothing has the members of its first list. -/
theorem contains_union_nil (a : List Place) (q : Place) : (union a []).contains q = a.contains q := by
  rw [contains_union]; simp

/-- The summary of a statement that uses `U` and defines nothing. -/
theorem simple_plain (sl : Slots) (U A : List Place) (q : Place) :
    (withHeld sl (union U A) A []).contains q = (simple sl U [] [] []).mem A q := by
  have h := simple_mem sl U [] [] [] (live := union U A) (A := A)
    (fun d => by simp only [contains_union, List.contains_nil, Bool.not_false, Bool.and_true]) q
  rwa [contains_union_nil] at h

/-- The summary of a statement with no block and no loop exit. -/
def stmtSum (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : LiveSum :=
  match s with
  | .pass | .drop _ | .dropIfPresent _ => LiveSum.id
  | .decl x _ init => simple sl (usesOpt sl init) (.var x :: sl.partsUnder x) (sl.partsUnder x) []
  | .refDecl _ e => simple sl (bindUses sl e) [] [] []
  | .assign p e =>
    if sl.isSlot p then
      simple sl (union (uses sl e) (sl.above p)) (sl.defines p) (sl.defines p)
        (if (uses sl e).contains p then heldBy sl [p] [] else [])
    else simple sl (union (uses sl e) (union (sl.of p) (indexUses sl p))) [] [] []
  | .expr (.place p) => simple sl (locatedUses sl p) [] [] []
  | .expr e | .discard e => simple sl (uses sl e) [] [] []
  | .print args => simple sl (usesList sl args) [] [] []
  | .ret v => ofPlaces (liveStmt prog sl env (.ret v) []) false
  | .loopExit _ | .ifElse .. | .whileLoop .. => LiveSum.id

/-- The ordinary statements, which do not choose a destination. -/
theorem stmtSum_mem (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (h : match s with | .ifElse .. | .whileLoop .. | .loopExit _ => False | _ => True)
    (A : List Place) (q : Place) :
    (liveStmt prog sl env s A).contains q = (stmtSum prog sl env s).mem A q := by
  match s with
  | .pass | .drop _ | .dropIfPresent _ =>
    simp only [liveStmt, stmtSum, id_mem]
  | .decl x t init =>
    simp only [liveStmt, stmtSum]
    have h := simple_mem sl (usesOpt sl init) (.var x :: sl.partsUnder x) (sl.partsUnder x) []
      (live := union (usesOpt sl init) (diff A (.var x :: sl.partsUnder x))) (A := A)
      (fun d => by simp only [contains_union, contains_diff]) q
    rwa [contains_union_nil] at h
  | .refDecl _ e => simp only [liveStmt, stmtSum]; exact simple_plain ..
  | .assign p e =>
    simp only [liveStmt, stmtSum]
    split
    · exact simple_mem sl _ _ _ _ (fun d => by simp only [contains_union, contains_diff]) q
    · have h := simple_mem sl (union (uses sl e) (union (sl.of p) (indexUses sl p))) [] [] []
        (live := union (uses sl e) (union (union (sl.of p) (indexUses sl p)) A)) (A := A)
        (fun d => by
          simp only [contains_union, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_assoc]) q
      rwa [contains_union_nil] at h
  | .expr e =>
    cases e <;> simp only [liveStmt, stmtSum] <;> exact simple_plain ..
  | .discard e => simp only [liveStmt, stmtSum]; exact simple_plain ..
  | .print args => simp only [liveStmt, stmtSum]; exact simple_plain ..
  | .ret v =>
    simp only [stmtSum, ofPlaces_mem, Bool.false_and, Bool.or_false]
    rfl
  | .loopExit _ | .ifElse .. | .whileLoop .. => exact h.elim

/-- A statement and the trees of its nested blocks. An ordinary statement
and a whole loop each have a closed summary, shared by every use. A jump
selects its destination, and a branch passes the destinations to both arms. -/
inductive LiveTree where
  | leaf (sum : Thunk LiveSum)
  | jump (k : LoopExit)
  | branch (hasExit : Bool) (sum : Inputs → LiveSum) (yes no : List LiveTree)
  | loop (sum : Thunk LiveSum) (body : List LiveTree)

/-- Whether this statement needs a destination supplied by the
surrounding loop. A nested loop binds its own destinations. -/
def LiveTree.hasExit : LiveTree → Bool
  | .branch has _ _ _ => has
  | .jump _ => true
  | .leaf _ | .loop .. => false

/-- An `if` without an exit to the enclosing loop needs just fallthrough.
Close it once, before composing with the following block, so a long tail
does not get copied into both branches at every preceding `if`. -/
def branchSum (has : Bool) (f : Inputs → LiveSum) : Inputs → LiveSum :=
  if has then f else
    let closed := Thunk.mk fun _ => f (fun _ => LiveSum.id)
    fun i => closed.get.comp (i .next)

/-- Substitute the three destinations into a statement's summary.
A loop binds its own exits and only sees the following statement. -/
def LiveTree.apply (t : LiveTree) (i : Inputs) : LiveSum :=
  match t with
  | .leaf s | .loop s _ => s.get.comp (i .next)
  | .jump k => i (.exit k)
  | .branch _ f _ _ => f i

/-- The summary of a block. Only fallthrough continues with the tail. -/
def blockSum : List LiveTree → Inputs → LiveSum
  | [], i => i .next
  | t :: ts, i => t.apply (before (blockSum ts i) i)

/-- The summary with all three destinations identified. Only loops
read this directly, and their summary is already closed. -/
def LiveTree.sum (t : LiveTree) : LiveSum :=
  match t with
  | .leaf s | .loop s _ => s.get
  | .jump _ | .branch .. => t.apply (fun _ => LiveSum.id)

mutual
/-- The summaries of a statement, built once, bottom up. -/
def treeStmt (prog : Program) (sl : Slots) (env : TyEnv) : Stmt → LiveTree
  | .ifElse c a b =>
    let ta := treeBlock prog sl env a
    let tb := treeBlock prog sl env b
    let has := ta.any LiveTree.hasExit || tb.any LiveTree.hasExit
    .branch has (branchSum has fun i => ifSum sl (uses sl c) (blockSum ta i) (blockSum tb i)) ta tb
  | .whileLoop c body =>
    let tb := treeBlock prog sl env body
    .loop ⟨fun _ => loopSum sl (uses sl c) (blockSum tb)⟩ tb
  | .loopExit k => .jump k
  | s => .leaf ⟨fun _ => stmtSum prog sl env s⟩

/-- The summaries of the statements of a block, each in the slots in scope before it. -/
def treeBlock (prog : Program) (sl : Slots) (env : TyEnv) : List Stmt → List LiveTree
  | [] => []
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    treeStmt prog sl env s :: treeBlock prog next types rest
end

mutual
/-- Each branch records exactly the exits that need an enclosing loop. -/
theorem treeStmt_hasExit (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) :
    (treeStmt prog sl env s).hasExit = Stmt.ownExits s := by
  cases s <;> simp only [treeStmt, LiveTree.hasExit, Stmt.ownExits, treeBlock_hasExit]
termination_by structural s

theorem treeBlock_hasExit (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) :
    (treeBlock prog sl env b).any LiveTree.hasExit = blockOwnExits b := by
  cases b <;> simp only [treeBlock, List.any_nil, List.any_cons, treeStmt_hasExit, treeBlock_hasExit, blockOwnExits]
termination_by structural b
end

theorem stmtSum_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (x : List Place × List Place) :
    stmtSum prog {sl with exits := x} env s = stmtSum prog sl env s := by
  cases s <;> simp only [stmtSum, uses_exits, usesList_exits, indexUses_exits] <;> try rfl
  case decl _ _ init => cases init <;> simp only [usesOpt, uses_exits] <;> rfl
  case refDecl _ e => cases e <;> simp only [bindUses, uses_exits, indexUses_exits] <;> rfl
  case expr e => cases e <;> simp only [locatedUses, indexUses_exits] <;> rfl
  case ret v => cases v <;> simp only [liveStmt, retUses, usesOpt, uses_exits] <;> rfl

mutual
/-- The tree leaves the destinations of exits open. -/
theorem treeStmt_exits (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (x : List Place × List Place) :
    treeStmt prog {sl with exits := x} env s = treeStmt prog sl env s := by
  cases s <;> simp only [treeStmt, stmtSum_exits, uses_exits, treeBlock_exits] <;> rfl
termination_by structural s

theorem treeBlock_exits (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (x : List Place × List Place) :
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

/-- The slots before a loop, with both exits bound on each iteration. -/
theorem loop_live (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (body : List Stmt) (A : List Place) :
    liveStmt prog sl env (.whileLoop c body) A =
      (let step := fun X => liveBlock prog (sl.atLoop body A X) env body X
       let start := union (uses sl c) A
       let held := heldBy sl (union (diff (union start (step start)) (step start))
         (diff (union start (step start)) A)) []
       union (union start held) (step (union start held))) := by
  simp only [liveStmt]
  split
  · next h => rw [h]; simp [union]
  · rfl

/-- The two exit atoms agree with the slots in scope wherever an exit
of the surrounding loop occurs. -/
def ExitInputs (sl : Slots) (has : Bool) (i : Inputs) (A : List Place) : Prop :=
  has = true → (∀ d, sl.exits.1.contains d = (i (.exit .breakLoop)).mem A d) ∧
    (∀ d, sl.exits.2.contains d = (i (.exit .continueLoop)).mem A d)

theorem ExitInputs.weaken {sl : Slots} {a b : Bool} {i : Inputs} {A : List Place}
    (h : ExitInputs sl a i A) (f : b = true → a = true) : ExitInputs sl b i A := fun hb => h (f hb)

mutual
/-- A statement's summary with all three inputs substituted. -/
theorem treeStmt_inputs (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (he : ExitInputs sl (Stmt.ownExits s) i A) (q : Place) :
    (liveStmt prog sl env s X).contains q = ((treeStmt prog sl env s).apply i).mem A q := by
  match s with
  | .loopExit k =>
    cases k
    · exact (he rfl).1 q
    · exact (he rfl).2 q
  | .ifElse c a b =>
    simp only [liveStmt, treeStmt, LiveTree.apply, branchSum, treeBlock_hasExit]
    split
    · exact ifSum_mem sl _ _ _ (treeBlock_inputs prog sl env a A X i hx
        (he.weaken fun ha => by simp [Stmt.ownExits, ha])) (treeBlock_inputs prog sl env b A X i hx
        (he.weaken fun hb => by simp [Stmt.ownExits, hb])) q
    · next no =>
      have free := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr no)
      have hd : ∀ d, X.contains d = LiveSum.id.mem X d := fun d => (id_mem X d).symm
      simp only [Thunk.get, comp_mem]
      refine Eq.trans (ifSum_mem sl _ _ _ (treeBlock_inputs prog sl env a X X (fun _ => LiveSum.id) hd
        (fun ha => by simp [free.1] at ha)) (treeBlock_inputs prog sl env b X X (fun _ => LiveSum.id) hd
        (fun hb => by simp [free.2] at hb)) q) ?_
      exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  | .whileLoop c body =>
    rw [loop_live]
    simp only [treeStmt, LiveTree.apply, Thunk.get, comp_mem]
    refine Eq.trans (loopSum_mem sl _ (blockSum (treeBlock prog sl env body))
      (fun Y => liveBlock prog (sl.atLoop body X Y) env body Y) X ?_ q) ?_
    · intro Y S hY d
      rw [← treeBlock_atLoop prog sl env body X Y]
      apply treeBlock_inputs prog _ env body X Y (atLoop S) hY
      intro h
      simp only [Slots.atLoop, h, ↓reduceIte, atLoop, id_mem]
      exact ⟨fun _ => trivial, hY⟩
    · exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
  | .ret _ | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl .. | .assign ..
  | .expr _ | .discard _ | .print _ =>
    rw [stmtSum_mem _ _ _ _ (by trivial)]
    simp only [treeStmt, LiveTree.apply, Thunk.get, comp_mem]
    exact mem_congr _ (fun d => by rw [hx, contains_toList]) q
termination_by structural s

/-- The slots live before a block after substituting its three inputs. -/
theorem treeBlock_inputs (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (A X : List Place) (i : Inputs) (hx : ∀ d, X.contains d = (i .next).mem A d)
    (he : ExitInputs sl (blockOwnExits b) i A) (q : Place) :
    (liveBlock prog sl env b X).contains q = (blockSum (treeBlock prog sl env b) i).mem A q := by
  match b with
  | [] => exact hx q
  | s :: rest =>
    simp only [liveBlock, treeBlock, blockSum]
    apply treeStmt_inputs
    · intro d
      apply treeBlock_inputs _ _ _ rest A X i hx
      unfold ExitInputs
      rw [scopeAfter_keeps_exits]
      exact he.weaken fun hr => by simp [blockOwnExits, hr]
    · exact fun hs => he (by simp [blockOwnExits, hs])
termination_by structural b
end

/-- Bind a statement's exits to the actual live slots in scope. -/
def exitSummaries (sl : Slots) : Inputs
  | .next => LiveSum.id
  | .exit .breakLoop => ofPlaces sl.exits.1 false
  | .exit .continueLoop => ofPlaces sl.exits.2 false

theorem exitSummaries_ok (sl : Slots) (a : Bool) (A : List Place) :
    ExitInputs sl a (exitSummaries sl) A := by
  intro _
  simp [exitSummaries, ofPlaces_mem]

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

theorem treeLoop_mem (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (b : List Stmt)
    (A : List Place) (q : Place) :
    (liveStmt prog sl env (.whileLoop c b) A).contains q =
      (treeStmt prog sl env (.whileLoop c b)).sum.mem A q := by
  rw [treeStmt_mem]
  simp only [treeStmt, LiveTree.apply, LiveTree.sum, comp_mem, exitSummaries]
  exact mem_congr _ (fun d => by rw [contains_toList, id_mem]) q

/-- The summaries of the blocks of an `if` or a loop at the root. -/
def LiveTree.kids : LiveTree → List LiveTree × List LiveTree
  | .branch _ _ a b => (a, b)
  | .loop _ b => (b, [])
  | .leaf _ | .jump _ => ([], [])

/-- Liveness depends only on the membership of the slots live after the statement. -/
theorem liveStmt_congr (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    {A A' : List Place} (h : SameMembers A A') :
    SameMembers (liveStmt prog sl env s A) (liveStmt prog sl env s A') := fun d => by
  rw [treeStmt_mem, treeStmt_mem]; exact mem_congr _ h d

end MojoGrimoire.Elab
