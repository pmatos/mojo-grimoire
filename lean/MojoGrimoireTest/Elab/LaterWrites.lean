import MojoGrimoire.Elab.LaterWrites

/-!
Count the searches in the open summary itself (#971). An alias can
hide a field without hiding an inherited write. A whole store can add
many different fields at once.
-/

namespace MojoGrimoireTest.Elab.LaterWrites

open MojoGrimoire.Core MojoGrimoire.Elab

private def x : Place := .var "x"
private def a : Place := .field x "a"
private def write (p : Place) : Stmt := .assign p (.call "C" [])
private def masked := { slotsOf [] [a] [] with aliases := [("x", [.var "y"])] }
private def test : Expr := .place (.var "t")

private def nested (n : Nat) : List Stmt :=
  (List.range n).foldl (fun body _ => [Stmt.whileLoop test body, write a]) []

private def reads (sl : Slots) (after : List Place) (body : List Stmt) :=
  (LaterWrites.block sl (Counted.contains after) body).trees.map (·.known)

-- A binding masks the write after it only in its own scope. The same
-- open summary answers the first store before that binding.
private def decl := Stmt.decl "x" .int (some (.int 0))
#guard reads (slotsOf [] [a] []) [] [write a, .refDecl "x" (.place (.var "y")), decl, write a] ==
  [[a], [], [], []]
#guard reads masked [a] [decl, write a] == [[a], []]
#guard reads masked [a] [decl, write a, .ret none] == [[], [], []]

-- The first field is queried before the store of all n siblings.
-- This forces the summary and a lookup in the promoted index.
private def wide (n : Nat) :=
  let field := fun i : Nat => Place.field x s!"f{i}"
  let sl := slotsOf [] ((List.range n).map field) []
  LaterWrites.block sl (Counted.contains []) [write (field 0), write x]

#guard (wide 4).trees.map (·.known) == [[.field x "f0"], []]
#guard reads (slotsOf [] [a, .field x "b", a] []) [] [write x, write x] ==
  [[a, .field x "b", a], []]

-- A masked hit costs a comparison and one alias test, even deep in
-- the nest. With n distinct fields, promotion and further insertions
-- cost n in total and there are n - 1 nonempty membership tests.
#eval do
  for n in [100, 200] do
    let hidden := (LaterWrites.block masked (Counted.contains []) (nested n)).work
    let siblings := (wide n).work
    unless hidden == 8 * n - 2 do
      throw (IO.userError s!"masked field at depth {n} took {hidden}")
    unless siblings == 7 * n + 12 do
      throw (IO.userError s!"whole store with {n} fields took {siblings}")

end MojoGrimoireTest.Elab.LaterWrites
