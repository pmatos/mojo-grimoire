import MojoGrimoire.Elab.Elaborate

/-!
Tests of the cost of elaborating deeply nested `if` statements (#304),
also inside a loop. No `if` walks its branches again to find the slots
live before it, so the work grows linearly with the depth: twice the depth
costs about twice the work, not four times. Nested loops are tested at a
small depth, where the walk of each loop's body for its liveness (#811)
still costs little, and the scan for assigned parts, which scans no loop
body twice (#834), alone at a large one. The work is
counted in heartbeats, the allocations that Lean counts, which do not
depend on the load of the machine. The bodies are built as syntax, so the
size of their source, which grows with the square of the depth through its
indentation, plays no part.
-/

namespace MojoGrimoireTest.Elab.Scaling

open MojoGrimoire.Core MojoGrimoire.Elab

private def a : Expr := .place (.var "a")

/-- `n` nested statements, each made by `wrap` from its inner block, around
`print(a)`. -/
private def nested (wrap : List Stmt → Stmt) : Nat → List Stmt
  | 0 => [.print [a]]
  | n + 1 => [wrap (nested wrap n)]

private def ifs (inner : List Stmt) : Stmt := .ifElse (.binary .gt a (.int 0)) inner []
private def loops (inner : List Stmt) : Stmt := .whileLoop (.binary .lt a (.int 0)) inner

private def ifLoops (inner : List Stmt) : Stmt := ifs [loops inner]

/-- The function `main` whose body is `var a = 1` followed by `block`. -/
private def mainOf (block : List Stmt) : FunDecl :=
  ⟨"main", [], .noneType, .decl "a" .int (some (.int 1)) :: block, none⟩

/-- The size of the elaborated body of `var a = 1` followed by `block`. -/
private def elaborated (block : List Stmt) : Nat :=
  let fd := mainOf block
  (elabFun { structs := [], funs := [fd] } fd).body.length

/-- One more than the number of the assigned parts of that body. -/
private def scanned (block : List Stmt) : Nat :=
  let fd := mainOf block
  (assignedParts { structs := [], funs := [fd] } [] fd.params fd.body).length + 1

/-- The heartbeats that `work` takes on `block`. The result is checked
before the second count, so that the work happens between the two. -/
private def cost (work : List Stmt → Nat) (block : List Stmt) : IO Nat := do
  let start ← IO.getNumHeartbeats
  let size := work block
  if size == 0 then throw (IO.userError "the work gave nothing")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

/-- Fails unless `work` on `body (2 * n)` costs less than three times what
it costs on `body n`; `work` is elaboration unless given. A first,
discarded count takes the one-time cost of starting the work, which would
otherwise inflate the count at depth `n`. -/
private def linear (name : String) (body : Nat → List Stmt) (n : Nat)
    (work : List Stmt → Nat := elaborated) : IO Unit := do
  let _ ← cost work (body n)
  let small ← cost work (body n)
  let large ← cost work (body (2 * n))
  unless large < 3 * small do
    throw (IO.userError s!"{name}: depth {n} took {small} heartbeats, depth {2 * n} took {large}")

-- Nested `if` statements, 2,000 and 4,000 deep.
#eval linear "if" (nested ifs) 2000

-- A loop whose body is `if` statements nested 2,000 and 4,000 deep.
#eval linear "if in a loop" (fun n => [loops (nested ifs n)]) 2000

-- Loops nested 8 and 16 deep, directly and each inside an `if`, through
-- the whole elaboration. Then the scan for assigned parts alone, 2,000 and
-- 4,000 deep, which the first checks guard: a scan that took time
-- exponential in the depth would fail them, not hang here.
#eval do
  linear "loop" (nested loops) 8
  linear "loop in an if" (nested ifLoops) 8
  linear "assigned parts of loops" (nested loops) 2000 scanned
  linear "assigned parts of loops in an if" (nested ifLoops) 2000 scanned

end MojoGrimoireTest.Elab.Scaling
