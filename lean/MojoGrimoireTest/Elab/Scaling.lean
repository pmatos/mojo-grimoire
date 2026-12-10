import MojoGrimoire.Elab.Elaborate

/-!
Tests of the cost of elaborating deeply nested `if` statements (#304),
also inside a loop. No `if` walks its branches again to find the slots
live before it, so the work grows linearly with the depth: twice the depth
costs about twice the work, not four times. The work is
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

/-- The size of the elaborated body of `var a = 1` followed by `block`. -/
private def elaborated (block : List Stmt) : Nat :=
  let fd : FunDecl := ⟨"main", [], .noneType, .decl "a" .int (some (.int 1)) :: block, none⟩
  (elabFun { structs := [], funs := [fd] } fd).body.length

/-- The heartbeats that elaborating `block` takes. The result is checked
before the second count, so that the work happens between the two. -/
private def cost (block : List Stmt) : IO Nat := do
  let start ← IO.getNumHeartbeats
  let size := elaborated block
  if size == 0 then throw (IO.userError "the body elaborated to nothing")
  let stop ← IO.getNumHeartbeats
  pure (stop - start)

/-- Fails unless elaborating `body (2 * n)` costs less than three times
what elaborating `body n` costs. -/
private def linear (name : String) (body : Nat → List Stmt) (n : Nat) : IO Unit := do
  let small ← cost (body n)
  let large ← cost (body (2 * n))
  unless large < 3 * small do
    throw (IO.userError s!"{name}: depth {n} took {small} heartbeats, depth {2 * n} took {large}")

-- Nested `if` statements, 2,000 and 4,000 deep.
#eval linear "if" (nested ifs) 2000

-- A loop whose body is `if` statements nested 2,000 and 4,000 deep.
#eval linear "if in a loop" (fun n => [loops (nested ifs n)]) 2000

end MojoGrimoireTest.Elab.Scaling
