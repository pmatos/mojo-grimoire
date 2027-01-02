import MojoGrimoire.Elab.MustWrite
import MojoGrimoire.Elab.LiveSummary

/-!
The live slots before a simple statement (#993). At a statement with many slots
still live, comparing every one of them with all the slots live after it makes a
block of declarations followed by reads cubic in its length. Before adding held
parts, a simple statement has the slots it uses and those carried through from the
slots live after it. Only a used slot can be absent from the latter. A return
compares its uses with the slots the caller keeps.

The original mutually recursive pair was compiled before these equalities.
Both `liveStmt` and `liveBlock` therefore have replacements that recurse
into each other. The two compiler simplifications preserve the lists
themselves, including duplicates and order.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place :=
  { eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl }

/-- Add just the assigned parts, sharing the live list when there are none. -/
def addParts (live parts : List Place) : List Place :=
  if parts.isEmpty then live else union live parts

theorem addParts_eq (live parts : List Place) : addParts live parts = union live parts := by
  unfold addParts
  split
  · next h => simp [List.isEmpty_iff.mp h, union]
  · rfl

/-- The live slots before a simple statement. Only used slots absent from
`after` can die here, since every slot in `kept` came from `after`. -/
def heldFrom (sl : Slots) (used kept after defined : List Place) : List Place :=
  let live := unionInto used kept
  if sl.parts.isEmpty then live else addParts live (heldBy sl (diff used after) defined)

/-- Restricting the search to those dying slots leaves all held parts in
field order. -/
theorem heldFrom_eq (sl : Slots) (used kept after defined : List Place)
    (h : kept ⊆ after) :
    heldFrom sl used kept after defined = withHeld sl (union used kept) after defined := by
  have dies : diff (union used kept) after = diff used after := by
    unfold diff union
    rw [List.filter_append]
    refine (congrArg (_ ++ ·) (List.filter_eq_nil_iff.mpr ?_)).trans (List.append_nil _)
    intro q hq
    simp [h (List.mem_filter.mp hq).1]
  simp only [heldFrom, unionInto_eq, withHeld, dies, addParts_eq]
  split
  · next nil => simp [heldBy, List.isEmpty_iff.mp nil, union]
  · rfl

/-- Reading an assignment's value and the places used to locate the
destination can be grouped before adding the slots live after it. -/
theorem union_group_places (a b c : List Place) : union (union a b) c = union a (union b c) := by
  unfold union
  simp only [List.append_assoc, List.filter_append, List.filter_filter]
  congr 3
  funext x
  change (!(union a b).contains x) = _
  rw [contains_union]
  simp [Bool.not_or]

mutual
/-- Use the smaller search for simple statements. A store that reads the
slot it replaces can also destroy parts of the old value, even if the new
one is still live. The control-flow cases keep their original rules. -/
def liveHeld (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (after : List Place) :
    List Place :=
  match s with
  | .decl x t init =>
    let parts := sl.partsUnder x
    heldFrom sl (declUses sl t init) (diff after (.var x :: parts)) after parts
  | .assign p e =>
    let used := uses sl e
    if sl.isSlot p then
      let defined := sl.defines p
      let live := heldFrom sl (union used (union (sl.above p) (sl.written e))) (diff after defined) after defined
      if used.contains p then addParts live (heldBy sl [p] []) else live
    else heldFrom sl (union used (union (sl.named p) (indexUses sl p))) after after []
  | .expr e =>
    if raiseCall e then heldFrom sl (usesStmt sl s) sl.raiseDest sl.raiseDest []
    else heldFrom sl (usesStmt sl s) after after []
  | .refDecl .. | .discard .. | .print .. =>
    heldFrom sl (usesStmt sl s) after after []
  | .ret value => heldFrom sl (retUses sl value) (sl.atReturn value) (sl.atReturn value) []
  | .ifElse c a b =>
    let no := blockHeld prog (sl.noArm c) env b after
    let exits := sl.armExits c (blockHeld prog (sl.noArm c) env b) after
    let yes := blockHeld prog (sl.yesArm c exits) env a (blockEnd c no after)
    let arms := runArms (armsRun c) yes no
    let live := union (uses sl c) (union arms.1 arms.2)
    union live (heldBy (sl.armParts c) (union (diff live arms.1) (diff live arms.2)) [])
  | .whileLoop c body =>
    if !canTake c true then union (uses sl c) after
    else if !canTake c false then
      union (uses sl c) (blockHeld prog (sl.atLoop after (uses sl c)) env body (uses sl c))
    else
      let start := union (uses sl c) after
      let first := blockHeld prog (sl.atLoop after start) env body start
      let head := union start first
      match heldBy sl (union (diff head first) (diff head after)) [] with
      | [] => head
      | held =>
        let start := union start held
        union start (blockHeld prog (sl.atLoop after start) env body start)
  | .loopExit k => sl.exits.at (.exit k)
  | .pass | .drop _ | .dropIfPresent _ => after

/-- Apply the smaller search at every statement of a block, including
the blocks of branches and loops. -/
def blockHeld (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (after : List Place) : List Place :=
  match b with
  | [] => after
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    liveHeld prog sl env s (blockHeld prog next types rest after)
end

mutual
theorem liveHeld_eq (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt)
    (after : List Place) :
    liveHeld prog sl env s after = liveStmt prog sl env s after := by
  have subset (a b : List Place) : diff a b ⊆ a := fun _ h => (List.mem_filter.mp h).1
  cases s with
  | decl => simp only [liveHeld, liveStmt, heldFrom_eq _ _ _ _ _ (subset _ _)]
  | assign p e =>
    simp only [liveHeld, liveStmt]
    split
    · rw [heldFrom_eq _ _ _ _ _ (subset _ _)]
      split
      · rw [addParts_eq]
      · simp [union]
    · rw [heldFrom_eq _ _ _ _ _ (List.Subset.refl _)]
      simp only [union_group_places]
  -- What an expression leaves behind depends on its form.
  | expr e =>
    cases e <;> simp only [liveHeld, liveStmt, usesStmt, raiseCall, Bool.false_eq_true, ↓reduceIte,
      heldFrom_eq _ _ _ _ _ (List.Subset.refl _)] <;> rfl
  | refDecl | print | discard =>
    simp only [liveHeld, liveStmt, usesStmt, heldFrom_eq _ _ _ _ _ (List.Subset.refl _)]
  | ret =>
    simp only [liveHeld, liveStmt, heldFrom_eq _ _ _ _ _ (List.Subset.refl _), withHeld]
  | ifElse c a b =>
    have hb : blockHeld prog (sl.noArm c) env b = liveBlock prog (sl.noArm c) env b :=
      funext (blockHeld_eq prog _ env b)
    simp only [liveHeld, liveStmt, hb, blockHeld_eq prog _ env a]
  | whileLoop _ body =>
    simp only [liveHeld, liveStmt, blockHeld_eq prog _ env body]
    generalize heldBy sl _ _ = parts
    cases parts <;> rfl
  | loopExit k => simp only [liveHeld, liveStmt]
  | _ => simp only [liveHeld, liveStmt]

theorem blockHeld_eq (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt)
    (after : List Place) :
    blockHeld prog sl env b after = liveBlock prog sl env b after := by
  cases b with
  | nil => simp only [blockHeld, liveBlock]
  | cons s rest =>
    simp only [blockHeld, liveBlock, liveHeld_eq prog sl env s, blockHeld_eq prog _ _ rest]
end

/-- Every statement gives the same ordered list of live slots. -/
@[csimp] theorem liveStmt_eq_liveHeld : liveStmt = liveHeld := by
  funext prog sl env s after
  exact (liveHeld_eq prog sl env s after).symm

/-- A whole block gives the same ordered list of live slots. -/
@[csimp] theorem liveBlock_eq_blockHeld : liveBlock = blockHeld := by
  funext prog sl env b after
  exact (blockHeld_eq prog sl env b after).symm

end MojoGrimoire.Elab
