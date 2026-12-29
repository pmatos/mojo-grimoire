import MojoGrimoire.Elab.LaterWrites

/-!
Assigned parts in the actual later-write traversal (#971). Keep the
work of building the shared trie in the measured result. The ordinary
slot test of a non-fieldwise target can still search the parts list.
-/

namespace MojoGrimoireTest.Elab.AssignedSelection

open MojoGrimoire.Core MojoGrimoire.Elab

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

private def answers (body : List Stmt) :=
  (LaterWrites.block sl (Counted.contains []) body).trees.map (·.known)

#guard answers [decl "x", write a, write b] == [[child, b, a, child, b], [], []]
#guard answers [write a, .whileLoop (.bool true) [write child, .loopExit .breakLoop]] ==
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

#guard (variables 4).trees.head!.known == [.field (.var "v1000") "a"]
#guard (siblings 4).trees.head!.known ==
  [.field x "f1000", .field (.field x "f1000") "a", .field (.field x "f1000") "a"]

-- Each old selection alone visited at least n cells for each of n
-- statements. Count even the new summary joins and reads against that.
#eval do
  let check (name : String) (sample : Nat → LaterWrites.OfBlock) : IO Unit := do
    let small := (sample 512).work
    let large := (sample 1024).work
    IO.println s!"{name} work {small} → {large}"
    unless small > 0 && large * 2 < 5 * small && large < 1024 * 1024 do
      throw (IO.userError s!"{name} took {small} → {large}")
  check "declarations" variables
  check "sibling fields" siblings

end MojoGrimoireTest.Elab.AssignedSelection
