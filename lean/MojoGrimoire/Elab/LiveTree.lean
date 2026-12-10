import MojoGrimoire.Elab.LiveSummaryStmt

/-!
The summaries of liveness of a whole body, built once
(`MojoGrimoire.Elab.LiveSummary`). A tree holds the summary of each
statement and, for an `if` or a loop, the trees of its blocks, so that
elaboration reads the slots live before a loop from its summary instead of
walking its body again at each enclosing loop, which made nested loops
quadratic (#811). The summaries find exactly the slots that `liveStmt` and
`liveBlock` find (`treeStmt_mem`); the order of those slots aside, the
slots live before a statement depend only on which slots are live after it.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check LiveSum

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- Two lists with the same members. -/
def SameMembers (a b : List Place) : Prop := ∀ d, a.contains d = b.contains d

namespace SameMembers

/-- A list has its own members. -/
theorem refl (a : List Place) : SameMembers a a := fun _ => rfl

/-- Having the same members is transitive. -/
theorem trans {a b c : List Place} (h1 : SameMembers a b) (h2 : SameMembers b c) : SameMembers a c :=
  fun d => (h1 d).trans (h2 d)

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

/-- Lists with the same members agree on every `any`. -/
theorem any_eq {a a' : List Place} (ha : SameMembers a a') (f : Place → Bool) : a.any f = a'.any f :=
  any_congr_contains ha f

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

/-- The parts that dying slots hold depend on the members of those slots. -/
theorem heldBy_eq (sl : Slots) {d d' : List Place} (h : SameMembers d d') (defined : List Place) :
    Elab.heldBy sl d defined = Elab.heldBy sl d' defined := by
  simp only [Elab.heldBy]; exact List.filter_congr fun x _ => by rw [any_eq h]

/-- The parts that dying slots with the same members hold are the same. -/
theorem heldBy (sl : Slots) {d d' : List Place} (h : SameMembers d d') (D : List Place) :
    SameMembers (Elab.heldBy sl d D) (Elab.heldBy sl d' D) := by
  rw [heldBy_eq sl h]; exact refl _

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

/-- The summary of a statement that holds no block. -/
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
  | .ifElse .. | .whileLoop .. => LiveSum.id

/-- The summaries of a statement and of the statements its blocks hold: a
statement without a block, an `if` with its branches, a loop with its
body. -/
inductive LiveTree where
  | leaf (sum : LiveSum)
  | branch (sum : LiveSum) (yes no : List LiveTree)
  | loop (sum : LiveSum) (body : List LiveTree)

/-- The summary of the statement at the root. -/
def LiveTree.sum : LiveTree → LiveSum
  | .leaf s | .branch s _ _ | .loop s _ => s

/-- The summary of a block, from those of its statements. -/
def blockSum : List LiveTree → LiveSum
  | [] => LiveSum.id
  | t :: ts => t.sum.comp (blockSum ts)


mutual
/-- The summaries of a statement, built once, bottom up. -/
def treeStmt (prog : Program) (sl : Slots) (env : TyEnv) : Stmt → LiveTree
  | .ifElse c a b =>
    let ta := treeBlock prog sl env a
    let tb := treeBlock prog sl env b
    .branch (ifSum sl (uses sl c) (blockSum ta) (blockSum tb)) ta tb
  | .whileLoop c body =>
    let tb := treeBlock prog sl env body
    .loop (loopSum sl (uses sl c) (blockSum tb)) tb
  | s => .leaf (stmtSum prog sl env s)

/-- The summaries of the statements of a block, each in the slots in scope before it. -/
def treeBlock (prog : Program) (sl : Slots) (env : TyEnv) : List Stmt → List LiveTree
  | [] => []
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    treeStmt prog sl env s :: treeBlock prog next types rest
end

/-- The slots live before a loop are those its body finds live before an iteration that starts
with the slots live after the loop, those its test uses and the parts that die at either edge. -/
theorem loop_live (prog : Program) (sl : Slots) (env : TyEnv) (c : Expr) (body : List Stmt) (A : List Place) :
    liveStmt prog sl env (.whileLoop c body) A =
      (let start := union (uses sl c) A
       let held := heldBy sl (union (diff (union start (liveBlock prog sl env body start))
         (liveBlock prog sl env body start)) (diff (union start (liveBlock prog sl env body start)) A)) []
       union (union start held) (liveBlock prog sl env body (union start held))) := by
  simp only [liveStmt]
  split
  · next h => rw [h]; simp [union]
  · rfl


mutual
/-- *Theorem: summaries find the live slots.* The summary of a statement finds live the slots
that `liveStmt` finds live before it. -/
theorem treeStmt_mem (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (A : List Place) (q : Place) :
    (liveStmt prog sl env s A).contains q = (treeStmt prog sl env s).sum.mem A q := by
  match s with
  | .pass | .drop _ | .dropIfPresent _ =>
    simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum, id_mem]
  | .decl x t init =>
    simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum]
    have h := simple_mem sl (usesOpt sl init) (.var x :: sl.partsUnder x) (sl.partsUnder x) []
      (live := union (usesOpt sl init) (diff A (.var x :: sl.partsUnder x))) (A := A)
      (fun d => by simp only [contains_union, contains_diff]) q
    rwa [contains_union_nil] at h
  | .refDecl _ e => simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum]; exact simple_plain ..
  | .assign p e =>
    simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum]
    split
    · exact simple_mem sl _ _ _ _ (fun d => by simp only [contains_union, contains_diff]) q
    · have h := simple_mem sl (union (uses sl e) (union (sl.of p) (indexUses sl p))) [] [] []
        (live := union (uses sl e) (union (union (sl.of p) (indexUses sl p)) A)) (A := A)
        (fun d => by
          simp only [contains_union, List.contains_nil, Bool.not_false, Bool.and_true, Bool.or_assoc]) q
      rwa [contains_union_nil] at h
  | .expr e =>
    cases e <;> simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum] <;> exact simple_plain ..
  | .discard e => simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum]; exact simple_plain ..
  | .print args => simp only [liveStmt, treeStmt, LiveTree.sum, stmtSum]; exact simple_plain ..
  | .ret v =>
    simp only [treeStmt, LiveTree.sum, stmtSum, ofPlaces_mem, Bool.false_and, Bool.or_false]
    rfl
  | .ifElse c a b =>
    simp only [liveStmt, treeStmt, LiveTree.sum]
    exact ifSum_mem sl _ _ _ (treeBlock_mem prog sl env a A) (treeBlock_mem prog sl env b A) q
  | .whileLoop c body =>
    rw [loop_live]
    simp only [treeStmt, LiveTree.sum]
    exact loopSum_mem sl _ _ _ (fun X d => treeBlock_mem prog sl env body X d) A q
termination_by structural s

/-- The summary of a block finds live the slots that `liveBlock` finds live before it. -/
theorem treeBlock_mem (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (A : List Place) (q : Place) :
    (liveBlock prog sl env b A).contains q = (blockSum (treeBlock prog sl env b)).mem A q := by
  match b with
  | [] => simp only [liveBlock, treeBlock, blockSum, id_mem]
  | s :: rest =>
    simp only [liveBlock, treeBlock, blockSum]
    rw [comp_mem, treeStmt_mem]
    exact LiveSum.mem_congr _ (fun d => by rw [treeBlock_mem, contains_toList]) q
termination_by structural b
end

/-- The summaries of the blocks of an `if` or a loop at the root. -/
def LiveTree.kids : LiveTree → List LiveTree × List LiveTree
  | .branch _ a b => (a, b)
  | .loop _ b => (b, [])
  | .leaf _ => ([], [])

/-- The slots live before a statement depend on the members of those live after it. -/
theorem liveStmt_congr (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) {A A' : List Place}
    (h : SameMembers A A') : SameMembers (liveStmt prog sl env s A) (liveStmt prog sl env s A') := fun d => by
  rw [treeStmt_mem, treeStmt_mem]; exact LiveSum.mem_congr _ h d

/-- The slots live before a block depend on the members of those live after it. -/
theorem liveBlock_congr (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) {A A' : List Place}
    (h : SameMembers A A') : SameMembers (liveBlock prog sl env b A) (liveBlock prog sl env b A') := fun d => by
  rw [treeBlock_mem, treeBlock_mem]; exact LiveSum.mem_congr _ h d

end MojoGrimoire.Elab
