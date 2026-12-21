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
  | .expr e =>
    if raiseCall e && sl.raising == .out then
      ofPlaces (withHeld sl (union (uses sl e) sl.keptOut) sl.keptOut []) false
    else simple sl (uses sl e) [] [] []
  | .discard e => simple sl (uses sl e) [] [] []
  | .print args => simple sl (usesList sl args) [] [] []
  | .ret v => ofPlaces (liveStmt prog sl env (.ret v) []) false
  | .loopExit _ | .ifElse .. | .whileLoop .. => LiveSum.id

/-- Whether `s` is a `raise` whose error jumps to a handler (`Raising`). -/
def raiseJumps (sl : Slots) : Stmt → Bool
  | .expr e => raiseCall e && sl.raising == .jump
  | _ => false

/-- An expression statement that is no `raise` jumping to a handler. -/
theorem expr_mem (sl : Slots) (e : Expr) (A : List Place) (q : Place)
    (hr : (raiseCall e && sl.raising == .jump) = false) :
    (if raiseCall e = true then withHeld sl (union (uses sl e) (sl.raiseDest A)) (sl.raiseDest A) []
      else withHeld sl (union (uses sl e) A) A []).contains q =
    (if (raiseCall e && sl.raising == .out) = true then
      ofPlaces (withHeld sl (union (uses sl e) sl.keptOut) sl.keptOut []) false
      else simple sl (uses sl e) [] [] []).mem A q := by
  cases hc : raiseCall e
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact simple_plain ..
  · cases hm : sl.raising
    · simp [Slots.raiseDest, hm, ofPlaces_mem]
    · simp [hc, hm] at hr
    · simp only [↓reduceIte, Slots.raiseDest, hm, Bool.true_and, beq_iff_eq, reduceCtorEq]
      exact simple_plain ..

/-- The ordinary statements, which do not choose a destination. -/
theorem stmtSum_mem (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (h : match s with | .ifElse .. | .whileLoop .. | .loopExit _ => False | _ => True)
    (hr : raiseJumps sl s = false) (A : List Place) (q : Place) :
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
    cases e <;> simp only [liveStmt, stmtSum]
    case place => exact simple_plain ..
    all_goals exact expr_mem sl _ A q hr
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
  | raise (sum : Thunk LiveSum)
  | branch (hasExit hasRaise : Bool) (sum : Inputs → LiveSum) (yes no : List LiveTree)
  | loop (sum : Thunk LiveSum) (body : List LiveTree)

/-- Whether this statement needs a destination supplied by the
surrounding loop. A nested loop binds its own destinations. -/
def LiveTree.hasExit : LiveTree → Bool
  | .branch has _ _ _ _ => has
  | .jump _ => true
  | .leaf _ | .raise _ | .loop .. => false

/-- Whether this statement holds a `raise` whose error goes to the handler
of a `try` around the statement. A `try` binds those of its own body. -/
def LiveTree.hasRaise : LiveTree → Bool
  | .branch _ has _ _ _ => has
  | .raise _ => true
  | .leaf _ | .jump _ | .loop .. => false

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
  | .raise s => s.get.comp (i .raised)
  | .branch _ _ f _ _ => f i

/-- The summary of a block. Only fallthrough continues with the tail. -/
def blockSum : List LiveTree → Inputs → LiveSum
  | [], i => i .next
  | t :: ts, i => t.apply (before (blockSum ts i) i)

/-- The summary with all three destinations identified. Only loops
read this directly, and their summary is already closed. -/
def LiveTree.sum (t : LiveTree) : LiveSum :=
  match t with
  | .leaf s | .loop s _ => s.get
  | .jump _ | .raise _ | .branch .. => t.apply (fun _ => LiveSum.id)

/-- The inputs of the cleanup of a `finally` as an error goes on from it:
the next statement is where the error goes (`Slots.raiseDest`). -/
def errInputs (sl : Slots) (i : Inputs) : Inputs
  | .next => match sl.raising with
    | .out => ofPlaces sl.keptOut false
    | .jump => i .raised
    | .through => i .next
  | t => i t

/-- Where the error of a `raise` in the protected body of an `if` headed by
`c` goes, given the trees `tb` of its second block and the inputs `i` of
the statement: under `$finally`, where its cleanup starts as the error goes
on from it; under `$try`, where its handler starts or past the statement. -/
def destSum (sl : Slots) (c : Expr) (tb : List LiveTree) (i : Inputs) : LiveSum :=
  if c == .call "$finally" [] then blockSum tb (errInputs sl i) else orSum (blockSum tb i) (i .next)

/-- The inputs of the first block of an `if` headed by `c`: in the
protected body of a `try` or a `finally`, the error of a `raise` goes to
`destSum`. -/
def armInputs (sl : Slots) (c : Expr) (tb : List LiveTree) (i : Inputs) : Inputs :=
  if guardsBody c then guarding (destSum sl c tb i) i else i

mutual
/-- The summaries of a statement, built once, bottom up. -/
def treeStmt (prog : Program) (sl : Slots) (env : TyEnv) : Stmt → LiveTree
  | .ifElse c a b =>
    let ta := treeBlock prog (sl.yesArm c []) env a
    let tb := treeBlock prog (sl.noArm c) env b
    let has := ta.any LiveTree.hasExit || tb.any LiveTree.hasExit
    let hasR := ((!guardsBody c || (c == .call "$finally" [] && sl.raising == .jump)) &&
      ta.any LiveTree.hasRaise) || tb.any LiveTree.hasRaise
    .branch has hasR (branchSum (has || hasR) fun i =>
      let arms := runArms (armsRun prog c a) (blockSum ta (armInputs sl c tb i)) (blockSum tb i)
      ifSum sl (uses sl c) arms.1 arms.2) ta tb
  | .whileLoop c body =>
    let tb := treeBlock prog sl.inLoop env body
    .loop ⟨fun _ => loopSum sl (uses sl c) (blockSum tb)⟩ tb
  | .loopExit k => .jump k
  | .expr e =>
    if raiseCall e && sl.raising == .jump then .raise ⟨fun _ => simple sl (uses sl e) [] [] []⟩
    else .leaf ⟨fun _ => stmtSum prog sl env (.expr e)⟩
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
  case expr e =>
    by_cases h : (raiseCall e && sl.raising == Raising.jump) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl
termination_by structural s

theorem treeBlock_hasExit (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) :
    (treeBlock prog sl env b).any LiveTree.hasExit = blockOwnExits b := by
  cases b <;> simp only [treeBlock, List.any_nil, List.any_cons, treeStmt_hasExit, treeBlock_hasExit, blockOwnExits]
termination_by structural b
end

end MojoGrimoire.Elab
