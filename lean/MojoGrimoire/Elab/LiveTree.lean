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
(`treeBlock_mem`). Membership depends only on the slots live after the
statement and where its ways out go, regardless of their order.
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
def stmtSum (sl : Slots) (s : Stmt) : LiveSum :=
  match s with
  | .pass | .drop _ | .dropIfPresent _ => LiveSum.id
  | .decl x t init => simple sl (declUses sl t init) (.var x :: sl.partsUnder x) (sl.partsUnder x) []
  | .refDecl _ e => simple sl (bindUses sl e) [] [] []
  | .assign p e =>
    if sl.isSlot p then
      simple sl (union (uses sl e) (union (sl.above p) (sl.written e))) (sl.defines p) (sl.defines p)
        (if (uses sl e).contains p then heldBy sl [p] [] else [])
    else simple sl (union (uses sl e) (union (sl.named p) (indexUses sl p))) [] [] []
  | .expr (.place p) => simple sl (locatedUses sl p) [] [] []
  | .expr e =>
    if raiseCall e && sl.raising == .out then
      ofPlaces (withHeld sl (union (uses sl e) sl.keptOut) sl.keptOut []) false
    else simple sl (uses sl e) [] [] []
  | .discard e => simple sl (discardUses sl e) [] [] []
  | .print args => simple sl (usesList sl args) [] [] []
  | .ret v =>
    let kept := if v.isSome then sl.kept.filter (!sl.returned.contains ·) else sl.kept
    ofPlaces (withHeld sl (union (retUses sl v) kept) kept []) false
  | .loopExit _ | .ifElse .. | .whileLoop .. => LiveSum.id

/-- Whether `s` is a `raise` whose error goes to a handler or a cleanup
(`Slots.wayOn`), or a `return` that goes to a cleanup. -/
def jumpsOut (sl : Slots) : Stmt → Bool
  | .expr e => raiseCall e && (sl.wayOn .raised).isSome
  | .ret _ => sl.returning
  | _ => false

/-- An expression statement that is no `raise` going to a handler. -/
theorem expr_mem (sl : Slots) (e : Expr) (A : List Place) (q : Place)
    (hr : (raiseCall e && (sl.wayOn .raised).isSome) = false) :
    (if raiseCall e = true then withHeld sl (union (uses sl e) sl.raiseDest) sl.raiseDest []
      else withHeld sl (union (uses sl e) A) A []).contains q =
    (if (raiseCall e && sl.raising == .out) = true then
      ofPlaces (withHeld sl (union (uses sl e) sl.keptOut) sl.keptOut []) false
      else simple sl (uses sl e) [] [] []).mem A q := by
  cases hc : raiseCall e
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    exact simple_plain ..
  · cases hm : sl.raising
    · simp [Slots.raiseDest, Slots.wayDest, Slots.wayOn, Slots.keptBy, hm, ofPlaces_mem]
    · simp [Slots.wayOn, hc, hm] at hr
    · simp [Slots.wayOn, hc, hm] at hr

/-- The ordinary statements, which do not choose a destination. -/
theorem stmtSum_mem (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (h : match s with | .ifElse .. | .whileLoop .. | .loopExit _ => False | _ => True)
    (hr : jumpsOut sl s = false) (A : List Place) (q : Place) :
    (liveStmt prog sl env s A).contains q = (stmtSum sl s).mem A q := by
  match s with
  | .pass | .drop _ | .dropIfPresent _ =>
    simp only [liveStmt, stmtSum, id_mem]
  | .decl x t init =>
    simp only [liveStmt, stmtSum]
    have h := simple_mem sl (declUses sl t init) (.var x :: sl.partsUnder x) (sl.partsUnder x) []
      (live := union (declUses sl t init) (diff A (.var x :: sl.partsUnder x))) (A := A)
      (fun d => by simp only [contains_union, contains_diff]) q
    rwa [contains_union_nil] at h
  | .refDecl _ e => simp only [liveStmt, stmtSum]; exact simple_plain ..
  | .assign p e =>
    simp only [liveStmt, stmtSum]
    split
    · exact simple_mem sl _ _ _ _ (fun d => by simp only [contains_union, contains_diff]) q
    · have h := simple_mem sl (union (uses sl e) (union (sl.named p) (indexUses sl p))) [] [] []
        (live := union (uses sl e) (union (union (sl.named p) (indexUses sl p)) A)) (A := A)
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
    simp only [jumpsOut] at hr
    simp only [stmtSum, ofPlaces_mem, Bool.false_and, Bool.or_false, liveStmt, withHeld,
      Slots.atReturn, Slots.retDest, hr, Bool.false_eq_true, ↓reduceIte]
  | .loopExit _ | .ifElse .. | .whileLoop .. => exact h.elim

/-- The summary of a `return` that goes to a cleanup, over the slots live
where it goes. -/
def retSum (sl : Slots) (v : Option Expr) : LiveSum :=
  (simple sl (retUses sl v) [] [] []).comp (without (if v.isSome then sl.returned else []))

/-- `retSum` finds live the slots live before a `return` to a cleanup. -/
theorem retSum_mem (prog : Program) (sl : Slots) (env : TyEnv) (v : Option Expr) (hr : sl.returning = true)
    (A : List Place) (q : Place) :
    (liveStmt prog sl env (.ret v) A).contains q = (retSum sl v).mem sl.exits.returned q := by
  have h := simple_plain sl (retUses sl v) (sl.atReturn v) q
  simp only [withHeld] at h
  simp only [liveStmt, retSum, comp_mem]
  rw [h]
  refine mem_congr _ (fun d => ?_) q
  rw [contains_toList, without_mem]
  cases v
  · simp [Slots.atReturn, Slots.retDest, hr]
  · apply Bool.eq_iff_iff.mpr
    simp [Slots.atReturn, Slots.retDest, hr, List.mem_filter]

/-- The summary of a statement with blocks: over the slots live after it
alone (`closed`), found once, or given where every way out of it goes. -/
inductive NodeSum where
  | closed (sum : Thunk LiveSum)
  | opened (sum : Inputs → LiveSum)

/-- The summary with its inputs substituted. -/
def NodeSum.at (s : NodeSum) (i : Inputs) : LiveSum :=
  match s with
  | .closed t => t.get.comp (i .next)
  | .opened f => f i

/-- A statement and the trees of its nested blocks. A `step` goes on to one
target, and its summary is over the slots live there: the next statement
for an ordinary one. A `node` holds blocks, and its summary takes where the
ways out of them go. `ways` are those that it reads. -/
inductive LiveTree where
  | step (t : LiveAtom.Target) (sum : Thunk LiveSum)
  | node (ways : List Way) (sum : NodeSum) (yes no : List LiveTree)

/-- Whether this statement needs to know where the way `w` goes. A loop
binds its own exits, a `finally` every way out of its body, and a `try` the
errors of its body. -/
def LiveTree.leaves (w : Way) : LiveTree → Bool
  | .step t _ => match t with
    | .next => false
    | .out v => v == w
  | .node ws _ _ _ => ws.contains w

/-- The ways that a node reads. -/
theorem LiveTree.leaves_node (w : Way) (ws : List Way) (f : NodeSum) (a b : List LiveTree) :
    (LiveTree.node ws f a b).leaves w = ws.contains w := rfl

/-- A statement with blocks but no way out needs just the slots live after
it. Close it once, before composing with the following block, so a long tail
does not get copied into both branches at every preceding `if`. -/
def closing (ws : List Way) (f : Inputs → LiveSum) : NodeSum :=
  if ws.isEmpty then .closed ⟨fun _ => f (fun _ => LiveSum.id)⟩ else .opened f

/-- Substitute the destinations into a statement's summary. -/
def LiveTree.apply (t : LiveTree) (i : Inputs) : LiveSum :=
  match t with
  | .step t s => s.get.comp (i t)
  | .node _ s _ _ => s.at i

/-- The summary of a block. Only its normal end continues with the tail. -/
def blockSum : List LiveTree → Inputs → LiveSum
  | [], i => i .next
  | t :: ts, i => t.apply (before (blockSum ts i) i)

/-- A summary for each way and one for the start of the second block, each
found when first asked for. -/
structure WaySums where
  fallen : Thunk LiveSum
  brk : Thunk LiveSum
  cont : Thunk LiveSum
  next : Thunk LiveSum
  raised : Thunk LiveSum
  returned : Thunk LiveSum
  around : Thunk LiveSum

/-- The summary for the way `w`. -/
def WaySums.at (s : WaySums) : Way → LiveSum
  | .exit .breakLoop => s.brk.get
  | .exit .continueLoop => s.cont.get
  | .exit .nextCase => s.next.get
  | .raised => s.raised.get
  | .returned => s.returned.get
  | .around => s.around.get

/-- The summaries that `f` gives. -/
def WaySums.of (fallen : Unit → LiveSum) (f : Way → LiveSum) : WaySums :=
  ⟨Thunk.mk fallen, Thunk.mk fun _ => f (.exit .breakLoop), Thunk.mk fun _ => f (.exit .continueLoop),
    Thunk.mk fun _ => f (.exit .nextCase), Thunk.mk fun _ => f .raised, Thunk.mk fun _ => f .returned,
    Thunk.mk fun _ => f .around⟩

theorem WaySums.of_at (e : Unit → LiveSum) (f : Way → LiveSum) (w : Way) : (WaySums.of e f).at w = f w := by
  rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> rfl

/-- Where the way `w` goes on to from the cleanup of a `finally`
(`Slots.wayDest`), given the inputs `i` of the statement. -/
def wayInput (sl : Slots) (i : Inputs) (w : Way) : LiveSum :=
  match sl.wayOn w with
  | some v => i (.out v)
  | none => ofPlaces (sl.keptBy w) false

/-- Where the ways out of the first block of an `if` headed by `c` go
(`Slots.armExits`), given the trees `tb` of its second block and the inputs
`i` of the statement. -/
def armSums (sl : Slots) (c : Expr) (tb : List LiveTree) (i : Inputs) : WaySums :=
  if c == .call "$finally" [] || c == .call "$leaving" [] then
    WaySums.of (fun _ => blockSum tb i) fun w => blockSum tb (before (wayInput sl i w) i)
  else WaySums.of (fun _ => blockSum tb i) fun
    | .raised | .exit .nextCase => blockSum tb i
    | .around => wayInput sl i .raised
    | w => i (.out w)

/-- The inputs of the first block of an `if` headed by `c`, given where its
ways out go: a protected body reads those that the statement binds. -/
def armInputs (c : Expr) (ways : WaySums) (i : Inputs) : Inputs
  | .next => blockEnd c ways.fallen.get (i .next)
  | .out w => if c == .call "$finally" [] || (c == .call "$leaving" [] && w != .raised) ||
        (c == .call "$try" [] && (w == .raised || w == .around)) || (c == casesHead && w == .exit .nextCase) then ways.at w
      else i (.out w)

/-- The way out of the statement by which the way `w` out of the first block
of an `if` headed by `c` goes on, if it goes on from there: a handler ends
the way of an error, and the cases after it that of a case that fails; one that passes
a handler goes on as an error of the statement, and a cleanup goes on along each way that does not leave the
function (`Slots.wayOn`). -/
def wayPast (sl : Slots) (c : Expr) (w : Way) : Option Way :=
  if c == .call "$finally" [] || (c == .call "$leaving" [] && w != .raised) then sl.wayOn w
  else if c == .call "$try" [] && w == .raised then none
  else if c == .call "$try" [] && w == .around then sl.wayOn .raised
  else if c == casesHead && w == .exit .nextCase then none
  else some w

/-- The ways out of an `if` headed by `c` whose blocks have the trees `ta` and `tb`. -/
def armWays (sl : Slots) (c : Expr) (ta tb : List LiveTree) : List Way :=
  Way.all.filter fun v => (Way.all.any fun w => ta.any (·.leaves w) && wayPast sl c w == some v) || tb.any (·.leaves v)

/-- The ways out of a loop whose body has the trees `tb`: all but its own
exits. A case lies in no loop inside its `match`, so it fails in none. -/
def loopWays (tb : List LiveTree) : List Way :=
  [.returned, .exit .nextCase, .raised, .around].filter fun w => tb.any (·.leaves w)

/-- The summary of an `if` whose branches, those that `run` of them, have the
summaries `yes` and `no`. When only the first runs, as where a cleanup
follows a body, it already holds what the second adds, and is shared. -/
def armsSum (sl : Slots) (uc : List Place) (run : Bool × Bool) (yes no : LiveSum) : LiveSum :=
  if run == (true, false) && sl.parts.isEmpty && yes.addsOnly then addBranch uc LiveSum.id yes
  else ifSum sl uc (runArms run yes no).1 (runArms run yes no).2

/-- `armsSum` finds live the slots live before an `if`. -/
theorem armsSum_mem (sl : Slots) (uc : List Place) (run : Bool × Bool) (Sa Sb : LiveSum)
    {A yes no : List Place} (hy : ∀ d, yes.contains d = Sa.mem A d) (hn : ∀ d, no.contains d = Sb.mem A d)
    (q : Place) :
    (let arms := runArms run yes no
     let live := union uc (union arms.1 arms.2)
     union live (heldBy sl (union (diff live arms.1) (diff live arms.2)) [])).contains q =
      (armsSum sl uc run Sa Sb).mem A q := by
  unfold armsSum
  split
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨rfl, hp⟩, ha⟩ := h
    rw [addBranch_mem uc _ _ rfl ha]
    simp only [runArms, ↓reduceIte, Bool.false_eq_true, heldBy, hp, List.filter_nil, contains_union,
      List.contains_nil, Bool.or_false, Bool.or_self, hy, id_mem, addsOnly_mem Sa ha]
    cases A.contains q <;> simp
  · refine ifSum_mem sl _ _ _ (fun d => ?_) (fun d => ?_) q <;> simp only [runArms] <;> split <;>
      first | exact hy d | exact hn d

mutual
/-- The summaries of a statement, built once, bottom up. -/
def treeStmt (prog : Program) (sl : Slots) (env : TyEnv) : Stmt → LiveTree
  | .ifElse c a b =>
    let ta := treeBlock prog (sl.yesArm c {}) env a
    let tb := treeBlock prog (sl.noArm c) env b
    let ws := armWays sl c ta tb
    .node ws (closing ws fun i =>
      let ways := armSums sl c tb i
      armsSum (sl.armParts c) (uses sl c) (armsRun c) (blockSum ta (armInputs c ways i))
        ways.fallen.get) ta tb
  | .whileLoop c body =>
    let tb := treeBlock prog sl env body
    let ws := loopWays tb
    .node ws (closing ws (if !canTake c true then fun i => orSum (ofPlaces (uses sl c) false) (i .next)
      else if canTake c false then loopSum sl (uses sl c) (blockSum tb)
      else foreverSum (uses sl c) (blockSum tb))) tb []
  | .loopExit k => .step (.out (.exit k)) ⟨fun _ => LiveSum.id⟩
  | .expr e =>
    match raiseCall e, sl.wayOn .raised with
    | true, some w => .step (.out w) ⟨fun _ => simple sl (uses sl e) [] [] []⟩
    | _, _ => .step .next ⟨fun _ => stmtSum sl (.expr e)⟩
  | .ret v =>
    if sl.returning then .step (.out .returned) ⟨fun _ => retSum sl v⟩
    else .step .next ⟨fun _ => stmtSum sl (.ret v)⟩
  | s => .step .next ⟨fun _ => stmtSum sl s⟩

/-- The summaries of the statements of a block, each in the slots in scope before it. -/
def treeBlock (prog : Program) (sl : Slots) (env : TyEnv) : List Stmt → List LiveTree
  | [] => []
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    treeStmt prog sl env s :: treeBlock prog next types rest
end

/-- Every way is one of `Way.all`. -/
theorem Way.mem_all (w : Way) : w ∈ Way.all := by rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> decide

/-- The ways of an `if`, one by one. -/
theorem armWays_contains (sl : Slots) (c : Expr) (ta tb : List LiveTree) (v : Way) :
    (armWays sl c ta tb).contains v =
      ((Way.all.any fun w => ta.any (·.leaves w) && wayPast sl c w == some v) || tb.any (·.leaves v)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [armWays, List.contains_iff_mem, List.mem_filter, Way.mem_all, true_and]

/-- The ways of a loop, one by one. -/
theorem loopWays_contains (tb : List LiveTree) (w : Way) :
    (loopWays tb).contains w = (!(w matches .exit .breakLoop | .exit .continueLoop) && tb.any (·.leaves w)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [loopWays, List.contains_iff_mem, List.mem_filter]
  rcases w with ⟨_ | _ | _⟩ | _ | _ | _ <;> simp

end MojoGrimoire.Elab
