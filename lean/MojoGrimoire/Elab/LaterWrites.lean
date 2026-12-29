import MojoGrimoire.Elab.Flat
import MojoGrimoire.Elab.PathWork

/-!
What the rest of each block assigns on every path, for every statement of a
body, collected from its end (#971).

A statement reads it only for the proper parts that it defines
(`MojoGrimoire.Elab.Flat.candidates`), so the pass keeps the answers for
those alone, in a tree with the shape of the body. The writes of each suffix
stay open across a binding of a reference (`MojoGrimoire.Elab.OpenMust`), so
a binding never triggers a new walk. The statements inside a branch or a loop ask the
rest of their own block first, and then what follows the statement that
holds them.

The work counts the list cells inspected and copied, those of each
answer among them, and each query passed on to an enclosing block.
A block needs the summaries of its proper suffixes. Its own summary
may never be read. In particular the first statement of a loop body
can itself be a loop whose path search no one needs. Defer that work
and charge it only at the use, including case and loop paths
(`MojoGrimoire.Elab.PathWork`).
-/

namespace MojoGrimoire.Elab.LaterWrites

open MojoGrimoire.Core MojoGrimoire.Check
open OwnedIndex (Roots)

local instance : LawfulBEq Place :=
  { eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl }

/-- Two scopes with the same assigned parts, in which the same variables die
field by field and the same names denote references. -/
structure Alike (sl sl' : Slots) : Prop where
  parts : sl.parts = sl'.parts
  fieldwise : sl.fieldwise = sl'.fieldwise
  bound : ∀ x, (sl.aliases.lookup x).isSome = (sl'.aliases.lookup x).isSome

/-- The scope after the statement `s`, as far as the writes of a block depend
on it: which names denote references, but not what they may point into. -/
def names (sl : Slots) : Stmt → Slots
  | .decl x t _ =>
    if iteratorArray t || holdsPointer t then { sl with aliases := (aliasName x t, []) :: sl.aliases } else sl
  | .refDecl x _ => { sl with aliases := (x, []) :: sl.aliases }
  | _ => sl

theorem bound_reach (sl : Slots) (env : TyEnv) (x : Name) :
    ((sl.reach env).aliases.lookup x).isSome = (sl.aliases.lookup x).isSome := by
  have look (f : Name × List Place → List Place) (l : List (Name × List Place)) :
      ((l.map fun p => (p.1, f p)).lookup x).isSome = (l.lookup x).isSome := by
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.lookup]; split <;> simp_all
  unfold Slots.reach
  simp only
  split
  · rfl
  · exact look (fun p => if sl.anywhere.contains p.1 then _ else p.2) _

/-- A statement binds the same names in both. -/
theorem Alike.after {sl sl' : Slots} (h : Alike sl sl') (prog : Program) (env : TyEnv) (s : Stmt) :
    Alike (names sl s) (scopeAfter prog sl' env s).1 := by
  have cons (y : Name) (os : List Place) (x : Name) :
      (((y, []) :: sl.aliases).lookup x).isSome = (((y, os) :: sl'.aliases).lookup x).isSome := by
    simp only [List.lookup]; split
    · rfl
    · exact h.bound x
  cases s with
  | decl x t init =>
    simp only [names, scopeAfter]
    split
    · exact ⟨h.parts, h.fieldwise, fun y => by rw [bound_reach]; exact cons _ _ y⟩
    · exact ⟨h.parts, h.fieldwise, fun y => by rw [bound_reach]; exact h.bound y⟩
  | refDecl x e => exact ⟨h.parts, h.fieldwise, fun y => by
      simp only [names, scopeAfter]; rw [bound_reach]; exact cons _ _ y⟩
  | pass => exact h
  | _ => exact ⟨h.parts, h.fieldwise, fun y => by
      simp only [names, scopeAfter]; rw [bound_reach]; exact h.bound y⟩

/-- Whether the slot `q` is assigned on every path by the suffix with the
writes `sum` in the scope `sl`, or past its end, as `outer` says. Charge
one step for passing the question on, even if both searches are empty. -/
def ask (sum : OpenMust) (sl : Slots) (outer : Place → Counted Bool) (q : Place) : Counted Bool :=
  let hit := Counted.contains sum.writes q
  let alias := if hit.value then Counted.bound sl.aliases (splitPlace q).1 else ⟨false, 0⟩
  if hit.value && !alias.value then ⟨true, hit.work + alias.work⟩
  else if sum.falls then
    let past := outer q
    ⟨past.value, hit.work + alias.work + 1 + past.work⟩
  else ⟨false, hit.work + alias.work⟩

theorem ask_value (sum : OpenMust) (sl : Slots) (outer : Place → Counted Bool) (q : Place) :
    (ask sum sl outer q).value =
      ((sum.writes.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) ||
        (sum.falls && (outer q).value)) := by
  simp only [ask, Counted.contains_value]
  cases sum.writes.contains q <;> cases sum.falls <;>
    cases h : (sl.aliases.lookup (splitPlace q).1).isSome <;>
    simp [Counted.bound_value, h]

/-- The question shared by a statement and its child blocks. Keep the
function in a field. Lean eta-expands a choice between functions into a
forwarding closure, even when the choice is made before the first call. -/
structure Query where
  run : Place → Counted Bool

/-- A suffix that falls through with no writes needs no new question. -/
def query (sum : OpenMust) (sl : Slots) (outer : Place → Counted Bool) : Query :=
  if sum.writes.isEmpty && sum.falls then ⟨outer⟩ else ⟨ask sum sl outer⟩

/-- The index omits inherited hits on fallthrough. A local hit thus
settles the question even when masked. Only a miss can need another
lookup. Keep the unmasked index for scopes before a binding. -/
def lookup (sum : PathWork.Summary) (sl : Slots) (outer : Place → Counted Bool) (q : Place) :
    Counted Bool :=
  let hit := sum.parts.find q
  if hit.value then
    let alias := Counted.bound sl.aliases (splitPlace q).1
    ⟨!alias.value, hit.work + alias.work⟩
  else if sum.falls then
    let past := outer q
    ⟨past.value, hit.work + 1 + past.work⟩
  else ⟨false, hit.work⟩

/-- As for an open list, share the continuation across empty suffixes. -/
def indexed (sum : PathWork.Summary) (sl : Slots) (outer : Place → Counted Bool) : Query :=
  match sum.parts with
  | .empty => query ⟨[], sum.falls⟩ sl outer
  | _ => ⟨lookup sum sl outer⟩

/-- The proper parts among `xs` that `later` finds assigned. The work includes
measuring both lists, and one full scan of the answers for each candidate, as
the statement's own test of retention may make. -/
def known (later : Place → Counted Bool) (xs : Counted (List Place)) : Counted (List Place) :=
  let hits := Counted.filter (fun q => if (splitPlace q).2.isEmpty then ⟨false, 0⟩ else later q) xs.value
  let n := xs.value.length
  let m := hits.value.length
  ⟨hits.value, xs.work + hits.work + n + m + n * m⟩

/-- What each statement of a block reads of the writes after it, `known`, and
the same for the blocks that it holds. -/
inductive Tree where
  | node (known : List Place) (yes no : List Tree)

instance : Inhabited Tree := ⟨.node [] [] []⟩

/-- What the statement itself reads. -/
def Tree.known : Tree → List Place
  | .node ps _ _ => ps

/-- The trees of the first block of an `if`, or of the body of a loop. -/
def Tree.yes : Tree → List Tree
  | .node _ a _ => a

/-- The trees of the second block of an `if`. -/
def Tree.no : Tree → List Tree
  | .node _ _ b => b

/-- The trees of the child blocks and their cost. The writes of a
compound statement may require a separate path search. -/
structure OfStmt where
  writes : Thunk (Counted (List Place))
  yes : List Tree
  no : List Tree
  work : Nat

def OfStmt.own (s : OfStmt) := s.writes.get.value

/-- The trees and their cost, with the additional work of the summary
kept in the summary itself until another statement needs it. -/
structure OfBlock where
  trees : List Tree
  summary : Thunk (Counted PathWork.Summary)
  work : Nat

def OfBlock.sum (b : OfBlock) := b.summary.get.value

/-- Only the blocks whose summaries contribute to the branch are
charged. A case uses its own continuations instead. -/
def branch (sl : Slots) (c : Expr) (a b : List Stmt) (yes no : OfBlock)
    (idx : Option Roots := none) : Counted (List Place) :=
  if c == .call "$try" [] || c == .bool true then ⟨yes.sum.writes, yes.summary.get.work⟩
  else if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then
    let joined := Counted.prepend no.sum.writes yes.sum.writes
    ⟨joined.value, yes.summary.get.work + no.summary.get.work + joined.work⟩
  else if c == casesHead then
    let failed := PathWork.walk (Flat.assignment idx sl) b (some []) (some []) (some [])
    let first := PathWork.walk (Flat.assignment idx sl) a (some []) failed.value (some [])
    ⟨first.value.getD [], failed.work + first.work⟩
  else
    let both := PathWork.common yes.sum.writes no.sum.writes
    ⟨both.value, yes.summary.get.work + no.summary.get.work + both.work⟩

/-- Compound statements define no candidates. Avoid even forcing their
writes to pass them as an unused argument. -/
def answers (sl : Slots) (s : Stmt) (later : Place → Counted Bool) (here : OfStmt)
    (idx : Option Roots := none) :=
  if Flat.simple s then known later (Flat.select idx sl s here.own) else ⟨[], 0⟩

theorem answers_eq (sl : Slots) (s : Stmt) (later : Place → Counted Bool) (here : OfStmt)
    (idx : Option Roots := none) :
    answers sl s later here idx = known later (Flat.select idx sl s here.own) := by
  cases s <;> cases idx <;> rfl

/-- Charge the statement visit now. Simple statements already supply
their writes for candidate selection. For a branch or loop, defer the
join and any path search until the block summary is read. -/
def cons (outer : Place → Counted Bool) (s : Stmt) (here : OfStmt) (tail : OfBlock) (hits : Counted (List Place)) : OfBlock :=
  let trees := Tree.node hits.value here.yes here.no :: tail.trees
  let work := here.work + tail.work + tail.summary.get.work + hits.work + 1
  -- Let the tail thunk go before inserting into its table.
  let suffix := tail.sum
  let summary := Thunk.mk fun _ =>
    PathWork.step outer s (Flat.simple s) here.writes.get suffix
  if Flat.simple s then ⟨trees, Thunk.pure ⟨summary.get.value, 0⟩, work + summary.get.work⟩
  else ⟨trees, summary, work⟩

theorem cons_trees (outer : Place → Counted Bool) (s : Stmt) (here : OfStmt) (tail : OfBlock) (hits : Counted (List Place)) :
    (cons outer s here tail hits).trees = .node hits.value here.yes here.no :: tail.trees := by
  unfold cons
  split <;> rfl

theorem cons_sum (outer : Place → Counted Bool) (s : Stmt) (here : OfStmt) (tail : OfBlock) (hits : Counted (List Place)) :
    (cons outer s here tail hits).sum = (PathWork.step outer s (Flat.simple s) here.writes.get tail.sum).value := by
  unfold cons
  split <;> rfl

mutual
/-- The writes of the statement `s` and the trees of its blocks, given what is
assigned `later`, after it. -/
def visit (idx : Option Roots) (sl : Slots) (later : Place → Counted Bool) : Stmt → OfStmt
  | .ifElse c a b =>
    let yes := walk idx sl later a
    let no := walk idx sl later b
    ⟨.mk fun _ => branch sl c a b yes no idx, yes.trees, no.trees, yes.work + no.work⟩
  | .whileLoop c a =>
    let body := walk idx sl later a
    let writes := Thunk.mk fun _ =>
      if c == .bool true then
        let paths := PathWork.walk (Flat.assignment idx sl) a none (some []) none
        ⟨paths.value.getD [], paths.work⟩
      else ⟨[], 0⟩
    ⟨writes, body.trees, [], body.work⟩
  | s =>
    let own := match s with
      | .assign p _ => Flat.assignment idx sl p
      | _ => Counted.mk [] 0
    ⟨.pure ⟨own.value, 0⟩, [], [], own.work⟩

/-- The trees of the statements of a block, given what is assigned past its
end, `outer`. -/
def walk (idx : Option Roots) (sl : Slots) (outer : Place → Counted Bool) : List Stmt → OfBlock
  | [] => ⟨[], .pure ⟨⟨[], .empty, true⟩, 0⟩, 0⟩
  | s :: rest =>
    let next := names sl s
    let tail := walk idx next outer rest
    let later := indexed tail.sum next outer
    let here := visit idx sl later.run s
    cons outer s here tail (answers sl s later.run here idx)
end

/-- Seed the traversal once. Child blocks and path searches share
the same index through every binding. -/
def block (sl : Slots) (outer : Place → Counted Bool) (b : List Stmt) : OfBlock :=
  let idx := Flat.prepare sl.parts b
  let r := walk idx.value sl outer b
  { r with work := idx.work + r.work }

def stmt (sl : Slots) := visit none sl

theorem names_parts (sl : Slots) (s : Stmt) : (names sl s).parts = sl.parts := by
  cases s <;> simp only [names] <;> split <;> rfl

theorem names_fieldwise (sl : Slots) (s : Stmt) : (names sl s).fieldwise = sl.fieldwise := by
  cases s <;> simp only [names] <;> split <;> rfl

theorem filter_mem (xs ys : List Place) (q : Place) :
    (xs.filter ys.contains).contains q = (xs.contains q && ys.contains q) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter]

mutual
/-- Each statement writes the same slots as its open summary. -/
theorem stmt_own {idx : Option Roots} (sl : Slots) (ok : Flat.Valid idx sl.parts) (later : Place → Counted Bool) (s : Stmt) (q : Place) :
    (visit idx sl later s).own.contains q = (OpenMust.stmt sl s).value.contains q := by
  match s with
  | .ifElse c a b =>
    change (branch sl c a b (walk idx sl later a) (walk idx sl later b) idx).value.contains q = _
    have ha := (block_sum sl ok later a q).1
    have hb := (block_sum sl ok later b q).1
    simp only [branch, OpenMust.stmt]
    split
    · exact ha
    · split
      · simp only [Counted.prepend_value, List.contains_append, ha, hb]
      · split
        · simp only [caseWrites, PathWork.walk_value, Flat.assignment_value ok]
        · simp only [PathWork.common_value, Counted.filter_value, Counted.contains_value,
            filter_mem, ha, hb]
  | .whileLoop c a =>
    change (if c == .bool true then
        let paths := PathWork.walk (Flat.assignment idx sl) a none (some []) none
        Counted.mk (paths.value.getD []) paths.work
      else ⟨[], 0⟩).value.contains q = _
    rw [OpenMust.stmt]
    split
    · simp only [loopWrites, PathWork.walk_value, Flat.assignment_value ok]
    · rfl
  | .assign p _ =>
    change (Flat.assignment idx sl p).value.contains q = (OpenMust.assignment sl p).value.contains q
    rw [Flat.assignment_value ok]
  | .pass | .decl .. | .refDecl .. | .expr _ | .discard _ | .print _ | .ret _
  | .drop _ | .dropIfPresent _ | .loopExit _ => rfl
termination_by structural s

/-- The branch and query views both represent the open summary. -/
theorem block_sum {idx : Option Roots} (sl : Slots) (ok : Flat.Valid idx sl.parts) (outer : Place → Counted Bool) (b : List Stmt) (q : Place) :
    PathWork.Represents outer (walk idx sl outer b).sum (OpenMust.block sl b).value q := by
  match b with
  | [] => exact ⟨rfl, rfl, fun _ => rfl⟩
  | s :: rest =>
    rw [OpenMust.block, walk, cons_sum,
      ← OpenMust.block_scope (names_parts sl s) (names_fieldwise sl s) rest]
    apply PathWork.step_mem
    · exact stmt_own sl ok _ s q
    · exact block_sum (idx := idx) (names sl s) (by rw [names_parts]; exact ok) outer rest q
termination_by structural b
end

/-- Even when the suffix omits every write, keep its return cutoff. -/
theorem query_value (sum : OpenMust) (sl : Slots) (outer : Place → Counted Bool) (q : Place) :
    ((query sum sl outer).run q).value =
      ((sum.writes.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) ||
        (sum.falls && (outer q).value)) := by
  unfold query
  split
  · next empty =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at empty
    simp [empty.1, empty.2]
  · exact ask_value sum sl outer q

/-- Reading an indexed proper part agrees with querying the unabridged
open list. On a masked hit the inherited answer is already false or
the path cannot reach it. -/
theorem indexed_value {outer : Place → Counted Bool} {sum : PathWork.Summary} {raw : OpenMust}
    {q : Place} (h : PathWork.Represents outer sum raw q) (sl : Slots)
    (proper : (splitPlace q).2.isEmpty = false) :
    ((indexed sum sl outer).run q).value =
      ((raw.writes.contains q && !(sl.aliases.lookup (splitPlace q).1).isSome) ||
        (raw.falls && (outer q).value)) := by
  have hit := h.2.2 proper
  have falls := h.2.1
  unfold indexed
  split
  · next empty =>
    rw [query_value]
    rw [empty, PathWork.Parts.find] at hit
    simp only [List.contains_nil, Bool.false_and, Bool.false_or, falls]
    grind
  · simp only [lookup, hit, falls, Counted.bound_value]
    split <;> grind

/-- A proper part has exactly the answer from all the writes of the suffix. -/
theorem ask_block {idx : Option Roots} {sl sl' : Slots} (ok : Flat.Valid idx sl.parts) (h : Alike sl sl') {outer : Place → Counted Bool} {w : List Place}
    (agree : ∀ q, (splitPlace q).2.isEmpty = false → (outer q).value = w.contains q)
    (b : List Stmt) (q : Place) (proper : (splitPlace q).2.isEmpty = false) :
    ((indexed (walk idx sl outer b).sum sl outer).run q).value = (mustWriteBlock sl' b w).contains q := by
  rw [indexed_value (block_sum sl ok outer b q) sl proper, h.bound, agree q proper,
      OpenMust.block_scope h.parts h.fieldwise b, OpenMust.block_mem]

/-- The candidates of a statement depend on the scope only as `Alike` says. -/
theorem candidates_alike {sl sl' : Slots} (h : Alike sl sl') (s : Stmt) (own : List Place) :
    (Flat.candidates sl s own).value = (Flat.candidates sl' s own).value := by
  cases s with
  | decl x t e => cases e <;> simp only [Flat.candidates, h.parts]
  | assign p e =>
    simp only [Flat.candidates]
    split
    · rfl
    · simp only [Counted.bound_value, h.bound]
  | _ => rfl

/-- The answers kept for a statement retain the same parts as all the writes
after it. -/
theorem retained_known {idx : Option Roots} {sl sl' : Slots} (ok : Flat.Valid idx sl.parts) (h : Alike sl sl') (s : Stmt) (later : Place → Counted Bool)
    {w : List Place} (agree : ∀ q, (splitPlace q).2.isEmpty = false → (later q).value = w.contains q) (after : List Place) :
    retained sl' (known later (Flat.select idx sl s (visit idx sl later s).own)).value after s =
      retained sl' w after s := by
  unfold retained
  refine List.filter_congr fun q hq => ?_
  cases hp : (splitPlace q).2.isEmpty
  · have mem := Flat.candidates_cover sl' s q hq hp
    have own : (Flat.select idx sl s (visit idx sl later s).own).value =
        (Flat.candidates sl s (OpenMust.stmt sl s).value).value := by
      rw [Flat.select_value ok]
      cases s with
      | assign p e =>
        change (Flat.candidates sl (.assign p e) (Flat.assignment idx sl p).value).value = _
        rw [Flat.assignment_value ok]
        rfl
      | _ => rfl
    rw [← candidates_alike h, ← OpenMust.stmt_scope h.parts h.fieldwise, ← own] at mem
    have ne : (splitPlace q).2 ≠ [] := by simpa using hp
    have : (known later (Flat.select idx sl s (visit idx sl later s).own)).value.contains q = w.contains q := by
      rw [← agree q hp]
      apply Bool.eq_iff_iff.mpr
      simp [known, Counted.filter_value, List.mem_filter, mem, ne]
    rw [this]
  · simp

end MojoGrimoire.Elab.LaterWrites
