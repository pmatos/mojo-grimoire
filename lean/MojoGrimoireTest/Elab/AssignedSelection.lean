import Lean.Compiler.IR.EmitUtil
import MojoGrimoire.Elab.Elaborate

/-!
Assigned parts in the actual later-write traversal (#971). Keep the
work of building the shared trie in the measured result, along with
slot tests, strict descendant queries and suffix summaries.
-/

namespace MojoGrimoireTest.Elab.AssignedSelection

open MojoGrimoire.Core MojoGrimoire.Elab

-- The original list rule, before sharing the exceptions with the trie.
-- Even its work on the direct-search fallback stays identical.
open MojoGrimoire.Check in
private def scannedSlot (sl : Slots) (p : Place) : Counted Bool :=
  let fw := Counted.bound sl.fieldwise (splitPlace p).1
  match p with
  | .var _ => ⟨!fw.value, fw.work⟩
  | _ =>
    if fw.value && (p matches .field (.var _) _) then ⟨true, fw.work⟩
    else if splitPlace.indexed p then ⟨false, fw.work⟩
    else
      let part := Counted.any (fun q => ⟨splitPlace q == splitPlace p, 0⟩) sl.parts
      ⟨part.value, fw.work + part.work⟩

private theorem scannedSlot_eq (sl : Slots) (p : Place) :
    scannedSlot sl p = OpenMust.slot sl p := by
  cases p with
  | field base _ => cases base <;> rfl
  | _ => rfl

private def x : Place := .var "x"
private def a : Place := .field x "a"
private def b : Place := .field x "b"
private def child : Place := .field a "z"
private def y : Place := .field (.var "y") "a"
private def write (p : Place) : Stmt := .assign p (.int 1)
private def decl (name : Name) : Stmt := .decl name .int (some (.int 0))
private def ps := [child, b, x, a, y, child, .transferred a, b]
private def sl := slotsOf [] ps []
private def idx := some (Flat.build ps).value

-- A declaration includes every entry for the name. A write uses
-- strict descendants only, even when two places have equal paths.
#guard (Flat.select idx sl (decl "x") []).value == [child, b, x, a, child, .transferred a, b]
#guard (Flat.assignment idx sl a).value == [a, child, child]
#guard (Flat.assignment idx sl x).value == [x, child, b, a, child, .transferred a, b]
#guard (Flat.assignment idx sl (.index x (.int 0))).value == []
#guard (Flat.present (Flat.build ps).value (Flat.path (.transferred child)).value).value
#guard !(Flat.present (Flat.build ps).value (Flat.path (.field b "z")).value).value

-- A path can have children but no terminal. Fieldwise status matters
-- only at the whole variable and its direct fields.
private def parts := [child, .transferred child, b, child]
private def ordinary := slotsOf [] parts []
private def fieldwise := slotsOf [("x", ["a", "b", "0"])] parts []
private def storesAt (scope : Slots) (p : Place) :=
  (Flat.assignment (some (Flat.build scope.parts).value) scope p).value

#guard storesAt ordinary a == []
#guard storesAt ordinary x == x :: parts
#guard storesAt fieldwise x == []
#guard storesAt fieldwise a == [a, child, .transferred child, child]
#guard storesAt fieldwise child == [child]
#guard storesAt fieldwise (.field b "missing") == []
#guard storesAt fieldwise (.field (.transferred x) "a") == []
#guard storesAt ordinary (.transferred b) == [.transferred b]
#guard storesAt ordinary (.field (.deref "x" (.int 0)) "b") == [.field (.deref "x" (.int 0)) "b"]

-- Even a terminal hit cannot turn an indexed place into a slot.
-- The direct field of a fieldwise parameter takes priority.
#guard storesAt ordinary (.field (.index b (.int 0)) "z") == []
#guard storesAt ordinary (.transferred (.index child (.int 0))) == []
#guard storesAt (slotsOf [] [.field x "0", a, b] []) (.field x "0") == []
#guard storesAt fieldwise (.field x "0") == [.field x "0"]
#guard (scannedSlot ordinary a).work == parts.length
#guard (scannedSlot fieldwise a).work == 1

private def answers (body : List Stmt) :=
  (LaterWrites.block sl (Counted.contains []) body).trees.map (·.known)

#guard answers [decl "x", write a, write b] == [[child, b, a, child, b], [], []]
#guard answers [write a, .whileLoop (.bool true) [write child, .loopExit .breakLoop]] ==
  [[child, child], []]
#guard answers [write a, .ifElse casesHead [.loopExit .nextCase] [write child]] ==
  [[child, child], []]
#guard answers [decl "x", .refDecl "x" (.place (.var "y")), write a] ==
  [[child, a, child], [], []]

/-- Every declaration and following whole write has its own part.
Branches require the same index on both sides. -/
private def variables (n : Nat) :=
  let names := (List.range n).map fun i => s!"v{1000 + i}"
  let parts := names.map fun name => Place.field (.var name) "a"
  let stores := names.map fun name => write (.var name)
  let body := names.map decl ++ [.ifElse (.place (.var "t")) stores stores]
  LaterWrites.block (slotsOf [] parts []) (Counted.contains []) body

/-- Each direct field of a fieldwise parameter owns two occurrences
of its child. A root-only index would still scan all siblings. -/
private def siblings (n : Nat) :=
  let names := (List.range n).map fun i => s!"f{1000 + i}"
  let fields := names.map (Place.field x)
  let parts := fields.flatMap fun p => [Place.field p "a", Place.field p "a"]
  let stores := fields.map write
  LaterWrites.block (slotsOf [("x", names)] parts []) (Counted.contains []) (stores ++ stores)

/-- Two rounds of ordinary stores. Searching through each first match
alone costs twice the sum from 1 through n, strictly more than n². -/
private def ordinarySiblings (n : Nat) :=
  let fields := (List.range n).map fun i => Place.field x s!"f{1000 + i}"
  let stores := fields.map write
  LaterWrites.block (slotsOf [] fields []) (Counted.contains []) (stores ++ stores)

/-- Each search misses despite a child at the path. Force a case and
a loop summary for every field, including the first one. -/
private def absentSiblings (n : Nat) :=
  let fields := (List.range n).map fun i => Place.field x s!"f{1000 + i}"
  let parts := fields.map fun p => Place.field p "a"
  let body := fields.flatMap fun p =>
    [Stmt.ifElse casesHead [.loopExit .nextCase] [write p],
     .whileLoop (.bool true) [write p, .loopExit .breakLoop]]
  LaterWrites.block (slotsOf [] parts []) (Counted.contains []) (.pass :: body)

#guard (variables 4).trees.head!.known == [.field (.var "v1000") "a"]
#guard (siblings 4).trees.head!.known ==
  [.field x "f1000", .field (.field x "f1000") "a", .field (.field x "f1000") "a"]
#guard (ordinarySiblings 3).trees.map (·.known) ==
  [[.field x "f1000"], [.field x "f1001"], [.field x "f1002"], [], [], []]
#guard (absentSiblings 3).sum.writes == []

-- In each shape the old searches alone visited at least n² cells
-- in total. Count even the new summary joins and reads against that.
#eval do
  let check (name : String) (sample : Nat → LaterWrites.OfBlock) : IO Unit := do
    let small := (sample 512).work
    let large := (sample 1024).work
    IO.println s!"{name} work {small} → {large}"
    unless small > 0 && large * 2 < 5 * small && large < 1024 * 1024 do
      throw (IO.userError s!"{name} took {small} → {large}")
  check "declarations" variables
  check "sibling fields" siblings
  check "ordinary sibling fields" ordinarySiblings
  check "absent sibling fields in cases and loops" absentSiblings

-- The ordinary search returns the same list. Check the compiled route
-- from the body to the counted pass and its indexed assignments.
open Lean IR in
run_meta do
  let env ← getEnv
  for (caller, callee) in [
      (``BlockPlan.body, ``LaterWrites.block), (``LaterWrites.block, ``Flat.prepare),
      (``LaterWrites.block, ``LaterWrites.walk), (``LaterWrites.walk, ``LaterWrites.visit),
      (``LaterWrites.visit, ``Flat.assignment), (``Flat.assignment, ``Flat.slot),
      (``Flat.assignment, ``Flat.below)] do
    let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
    unless (collectUsedDecls env [decl]).any (callee.isPrefixOf ·) do
      throwError "expected {caller} to call {callee} for assigned parts"

end MojoGrimoireTest.Elab.AssignedSelection
