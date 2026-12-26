import MojoGrimoire.Elab.LoopWritesScope
import MojoGrimoire.Elab.ElaborateCongr

/-!
The slots a suffix assigns on every path, before its reference bindings
are known (#971, #1004). Each assignment writes the slots it would write
if its name denoted no reference. Whether it does is tested at a query,
once, for the queried root. A slot passed in from outside the block
survives even a reference with its name, unless a return cuts off the
suffix. Only the members of these sets matter to destruction.

The pass counts each statement visited and each list cell inspected,
including nested searches. A place comparison or path test at one cell
counts as one inspection regardless of the depth of the place.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

local instance : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}

/-- A result and the work of finding it. -/
structure Counted (α : Type) where
  value : α
  work : Nat

namespace Counted
variable {α : Type}

/-- Search through the first match, charging the test at each cell visited. -/
def any (test : α → Counted Bool) : List α → Counted Bool
  | [] => ⟨false, 0⟩
  | x :: xs =>
    let hit := test x
    if hit.value then ⟨true, hit.work + 1⟩ else
      let tail := any test xs
      ⟨tail.value, hit.work + 1 + tail.work⟩

theorem any_value (test : α → Counted Bool) (xs : List α) :
    (any test xs).value = xs.any (fun x => (test x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).value <;> simp [any, h, ih]

/-- Search for a member. -/
def contains [BEq α] (xs : List α) (x : α) : Counted Bool :=
  any (fun y => ⟨x == y, 0⟩) xs

theorem contains_value [BEq α] (xs : List α) (x : α) : (contains xs x).value = xs.contains x := by
  simp only [contains, any_value, List.contains_eq_any_beq]

/-- Search for a name among bindings. -/
def bound (xs : List (Name × α)) (x : Name) : Counted Bool :=
  any (fun y => ⟨x == y.1, 0⟩) xs

theorem bound_value (xs : List (Name × α)) (x : Name) :
    (bound xs x).value = (xs.lookup x).isSome := by
  simp only [bound, any_value]
  induction xs with
  | nil => rfl
  | cons y ys ih => cases h : x == y.1 <;> simp [List.lookup, h, ih]

/-- Keep each match, charging the test at every cell. -/
def filter (test : α → Counted Bool) : List α → Counted (List α)
  | [] => ⟨[], 0⟩
  | x :: xs =>
    let hit := test x
    let tail := filter test xs
    ⟨if hit.value then x :: tail.value else tail.value, hit.work + 1 + tail.work⟩

theorem filter_value (test : α → Counted Bool) (xs : List α) :
    (filter test xs).value = xs.filter (fun x => (test x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [filter, List.filter_cons, ih]

/-- Prepend the first list, visiting only its cells. -/
def prepend (ys : List α) : List α → Counted (List α)
  | [] => ⟨ys, 0⟩
  | x :: xs =>
    let tail := prepend ys xs
    ⟨x :: tail.value, tail.work + 1⟩

theorem prepend_value (ys xs : List α) : (prepend ys xs).value = xs ++ ys := by
  induction xs <;> simp_all [prepend]

end Counted

/-- Writes before masking references, and whether to include the slots
inherited from after this suffix. -/
structure OpenMust where
  writes : List Place
  falls : Bool

namespace OpenMust

/-- Whether a place would be a slot if its root named no reference. -/
def slot (sl : Slots) (p : Place) : Counted Bool :=
  let fw := Counted.bound sl.fieldwise (splitPlace p).1
  match p with
  | .var _ => ⟨!fw.value, fw.work⟩
  | _ =>
    if fw.value && (p matches .field (.var _) _) then ⟨true, fw.work⟩
    else if splitPlace.indexed p then ⟨false, fw.work⟩
    else
      let part := Counted.any (fun q => ⟨splitPlace q == splitPlace p, 0⟩) sl.parts
      ⟨part.value, fw.work + part.work⟩

theorem slot_value (sl : Slots) (p : Place) :
    sl.isSlot p = (!(sl.aliases.lookup (splitPlace p).1).isSome && (slot sl p).value) := by
  simp only [Slots.isSlot, slot, Counted.bound_value, Counted.any_value, Slots.isPart]
  cases sl.aliases.lookup (splitPlace p).1
  · cases sl.fieldwise.lookup (splitPlace p).1 <;> cases splitPlace.indexed p <;>
      (cases p with
      | field q _ => cases q <;> simp
      | _ => simp)
  · rfl

/-- Writes made by an assignment, including the assigned parts below it. -/
def assignment (sl : Slots) (p : Place) : Counted (List Place) :=
  let ok := slot sl p
  if ok.value then
    let parts := Counted.filter (fun q => ⟨belowPlace p q, 0⟩) sl.parts
    ⟨p :: parts.value, ok.work + parts.work⟩
  else ⟨[], ok.work⟩

/-- Mask the writes of an aliased root. Every slot an assignment defines
has the root of its target. -/
theorem assignment_mem (sl : Slots) (p q : Place) :
    ((assignment sl p).value.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) =
      (if sl.isSlot p then sl.defines p else []).contains q := by
  have root (h : q ∈ sl.defines p) : (splitPlace q).1 = (splitPlace p).1 := by
    simp only [Slots.defines, List.mem_cons, List.mem_filter, belowPlace, Bool.and_eq_true] at h
    rcases h with rfl | ⟨_, ⟨⟨he, _⟩, _⟩⟩
    · rfl
    · exact (eq_of_beq he).symm
  have ha : (assignment sl p).value = if (slot sl p).value then sl.defines p else [] := by
    cases h : (slot sl p).value <;> simp [assignment, h, Slots.defines, Counted.filter_value]
  rw [ha, slot_value]
  by_cases h : q ∈ sl.defines p
  · rw [root h]; cases (slot sl p).value <;> cases sl.aliases.lookup (splitPlace p).1 <;> simp [h]
  · cases he : (slot sl p).value <;> simp [h]

/-- Prepend the writes of the first statement. Only a return in this
block, not a return inside a branch, cuts off all later writes. -/
def step (s : Stmt) (own : Counted (List Place)) (tail : Counted OpenMust) : Counted OpenMust :=
  let work := own.work + tail.work + 1
  match s with
  | .ret _ => ⟨⟨[], false⟩, work⟩
  | _ =>
    let joined := Counted.prepend tail.value.writes own.value
    ⟨⟨joined.value, tail.value.falls⟩, work + joined.work⟩

mutual
/-- An assignment writes the slots it defines. A conditional writes the
slots both branches write, or its first when it is always taken, a `try` those of its protected body, and a
`finally` those of either block. A loop might never run, but a `while True` does. -/
def stmt (sl : Slots) : Stmt → Counted (List Place)
  | .assign p _ => assignment sl p
  | .ifElse c a b =>
    let yes := block sl a
    if c == .call "$try" [] || c == .bool true then ⟨yes.value.writes, yes.work⟩ else
    let no := block sl b
    if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then
      let either := Counted.prepend no.value.writes yes.value.writes
      ⟨either.value, yes.work + no.work + either.work⟩ else
    if c == casesHead then ⟨caseWrites (fun p => (assignment sl p).value) a b, 0⟩ else
    let both := Counted.filter (Counted.contains no.value.writes) yes.value.writes
    ⟨both.value, yes.work + no.work + both.work⟩
  | .whileLoop c a => if c == .bool true then ⟨loopWrites (fun p => (assignment sl p).value) a, 0⟩ else ⟨[], 0⟩
  | _ => ⟨[], 0⟩

/-- Summarize every suffix from the end of the block. Crossing a reference
binding leaves the summary intact. -/
def block (sl : Slots) : List Stmt → Counted OpenMust
  | [] => ⟨⟨[], true⟩, 0⟩
  | s :: rest => step s (stmt sl s) (block sl rest)
end

/-- Read one slot. Only writes inside the suffix are masked by a reference
binding. A return also cuts off writes inherited from outside. -/
def query (sum : OpenMust) (sl : Slots) (after : List Place) (q : Place) : Counted Bool :=
  let hit := Counted.contains sum.writes q
  let alias := if hit.value then Counted.bound sl.aliases (splitPlace q).1 else ⟨false, 0⟩
  if hit.value && !alias.value then ⟨true, hit.work + alias.work⟩ else
    let inherited := if sum.falls then Counted.contains after q else ⟨false, 0⟩
    ⟨inherited.value, hit.work + alias.work + inherited.work⟩

theorem query_value (sum : OpenMust) (sl : Slots) (after : List Place) (q : Place) :
    (sum.query sl after q).value =
      ((sum.writes.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) ||
        (sum.falls && after.contains q)) := by
  simp only [query, Counted.contains_value]
  cases sum.writes.contains q <;> cases sum.falls <;>
    cases h : (sl.aliases.lookup (splitPlace q).1).isSome <;>
    simp [Counted.bound_value, Counted.contains_value, h]

mutual
/-- The writes of a statement in a given scope exclude just the places
whose roots name references. -/
theorem stmt_mem (sl : Slots) (s : Stmt) (q : Place) :
    ((stmt sl s).value.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) =
      (mustWrite sl s).contains q := by
  match s with
  | .assign p _ => simp only [stmt, mustWrite, assignment_mem]
  | .ifElse c a b =>
    have ha := block_mem sl a [] q
    have hb := block_mem sl b [] q
    simp only [List.contains_nil, Bool.and_false, Bool.or_false] at ha hb
    simp only [stmt, mustWrite]
    split
    · exact ha
    · split
      · simp only [Counted.prepend_value]
        rw [contains_union, ← ha, ← hb, List.contains_append, Bool.and_or_distrib_right]
      · split
        · exact caseWrites_mask (fun p => assignment_mem sl p q) a b
        · simp only [Counted.filter_value, Counted.contains_value]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_filter] at *
          grind
  | .whileLoop c a =>
    simp only [stmt, mustWrite]
    split
    · exact loopWrites_mask (fun p => assignment_mem sl p q) a
    · simp only [List.contains_nil, Bool.false_and]
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ => simp only [stmt, mustWrite, List.contains_nil, Bool.false_and]
termination_by structural s

/-- Every suffix gives the members of the slots it assigns on every path,
in any scope, including the slots inherited past its end. -/
theorem block_mem (sl : Slots) (b : List Stmt) (after : List Place) (q : Place) :
    (((block sl b).value.writes.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) ||
      ((block sl b).value.falls && after.contains q)) = (mustWriteBlock sl b after).contains q := by
  match b with
  | [] => simp [block, mustWriteBlock]
  | s :: rest =>
    have hs := stmt_mem sl s q
    have ht := block_mem sl rest after q
    cases s <;> simp only [block, step, mustWriteBlock, Counted.prepend_value, List.contains_append,
      contains_union, ← hs, ← ht, List.contains_nil] <;> grind
termination_by structural b
end

/-- The answer for one slot is exactly membership in the writes of the
block in the queried scope. -/
theorem query_mem (sl : Slots) (b : List Stmt) (after : List Place) (q : Place) :
    ((block sl b).value.query sl after q).value = (mustWriteBlock sl b after).contains q := by
  rw [query_value, block_mem]

mutual
/-- The statement summary depends only on the assigned parts and which
variables die field by field. -/
theorem stmt_scope {sl sl' : Slots} (hp : sl.parts = sl'.parts) (hf : sl.fieldwise = sl'.fieldwise)
    (s : Stmt) : stmt sl s = stmt sl' s := by
  match s with
  | .assign p _ => simp only [stmt, assignment, slot, hp, hf]
  | .ifElse _ a b => simp only [stmt, block_scope hp hf a, block_scope hp hf b, assignment, slot, hp, hf]
  | .whileLoop _ a => simp only [stmt, assignment, slot, hp, hf]
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ => simp only [stmt]
termination_by structural s

/-- The same holds for a block, including its work. -/
theorem block_scope {sl sl' : Slots} (hp : sl.parts = sl'.parts) (hf : sl.fieldwise = sl'.fieldwise)
    (b : List Stmt) : block sl b = block sl' b := by
  match b with
  | [] => simp only [block]
  | s :: rest => simp only [block, stmt_scope hp hf s, block_scope hp hf rest]
termination_by structural b
end

/-- One step back over any statement, including a reference binding, uses
the summary of the suffix in the scope after the statement. -/
theorem step_scope (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (rest : List Stmt) :
    step s (stmt sl s) (block (scopeAfter prog sl env s).1 rest) = block sl (s :: rest) := by
  rw [block, block_scope (sl' := sl) (by cases s <;> rfl) (by cases s <;> rfl) rest]

/-- Test the defined slots for retention. Only proper parts need a query. -/
def retain (sum : OpenMust) (sl : Slots) (inherited after defined : List Place) : Counted (List Place) :=
  Counted.filter (fun q =>
    if (splitPlace q).2.isEmpty then ⟨false, 0⟩ else
      let written := sum.query sl inherited q
      if written.value then ⟨false, written.work⟩ else
        let live := Counted.any (fun p => ⟨belowPlace p q, 0⟩) after
        ⟨live.value, written.work + live.work⟩) defined

/-- Reading the summary preserves the exact order and multiplicity of
the retained parts. -/
theorem retain_eq (sl : Slots) (b : List Stmt) (inherited after : List Place) (s : Stmt) :
    ((block sl b).value.retain sl inherited after (defs sl s)).value =
      retained sl (mustWriteBlock sl b inherited) after s := by
  simp only [retain, retained, Counted.filter_value]
  refine List.filter_congr fun q _ => ?_
  cases (splitPlace q).2.isEmpty <;> simp only [query_mem] <;>
    cases (mustWriteBlock sl b inherited).contains q <;> simp [Counted.any_value]

end OpenMust

/-- What a suffix assigns depends only on membership in the inherited writes. -/
theorem mustWriteBlock_members (sl : Slots) (b : List Stmt) {a a' : List Place} (h : SameMembers a a') :
    SameMembers (mustWriteBlock sl b a) (mustWriteBlock sl b a') := fun q => by
  rw [← OpenMust.block_mem, ← OpenMust.block_mem, h]

/-- Retention depends only on membership in the writes and live slots. -/
theorem retained_members (sl : Slots) {w w' a a' : List Place} (hw : SameMembers w w')
    (ha : SameMembers a a') (s : Stmt) : retained sl w a s = retained sl w' a' s := by
  rw [retained_congr sl w ha]
  simp only [retained]
  exact List.filter_congr fun q _ => by rw [hw]

end MojoGrimoire.Elab
