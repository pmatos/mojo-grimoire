import MojoGrimoire.Check.State

/-!
What a `while True` assigns on every path out of it (#1593). Its body runs at least once, so an
assignment that no `break` or `return` skips happens before the loop is left. A `match`
runs a case and, where it fails, the cases after it, so a place that each of them assigns counts too.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- What both ways of a branch assign: a way that starts the loop again leaves it to the other. -/
def bothWays : Option (List Place) → Option (List Place) → Option (List Place)
  | none, b => b
  | a, none => a
  | some a, some b => some (a.filter b.contains)

mutual
/-- The places that every path from the statement on assigns until it leaves the loop, given those
of the paths that start the loop again, `around`, of the paths on which a `case` fails, `failed`
(`LoopExit.nextCase`), and of the paths after the statement, `after`. What an assignment to a place assigns is `own`.
A `break` and a `return` leave the loop. No path is `none`. -/
def pathWrites (own : Place → List Place) : Stmt → (around failed after : Option (List Place)) → Option (List Place)
  | .assign p _, _, _, after => after.map (union (own p))
  | .ifElse c a b, around, failed, after =>
    if c == .call "$try" [] || c == .bool true then pathWritesBlock own a around failed after
    else if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then
      pathWritesBlock own a around failed (pathWritesBlock own b around failed after)
    else if c == casesHead then pathWritesBlock own a around (pathWritesBlock own b around failed after) after
    else bothWays (pathWritesBlock own a around failed after) (pathWritesBlock own b around failed after)
  | .whileLoop c a, _, _, after =>
    if c == .bool true then after.map (union ((pathWritesBlock own a none (some []) none).getD [])) else after
  | .ret _, _, _, _ => some []
  | .loopExit k, around, failed, _ => match k with
    | .breakLoop => some []
    | .continueLoop => around
    | .nextCase => failed
  | _, _, _, after => after

/-- The places that every path from the start of a block on assigns (`pathWrites`). -/
def pathWritesBlock (own : Place → List Place) :
    List Stmt → (around failed after : Option (List Place)) → Option (List Place)
  | [], _, _, after => after
  | s :: rest, around, failed, after =>
    pathWrites own s around failed (pathWritesBlock own rest around failed after)
end

/-- The places that the body `b` of a `while True` assigns on every path out of the loop, none for a loop that
is never left. -/
def loopWrites (own : Place → List Place) (b : List Stmt) : List Place :=
  (pathWritesBlock own b none (some []) none).getD []

/-- The places that a `case`, `a`, and what runs when it fails, `b`, assign on every path. -/
def caseWrites (own : Place → List Place) (a b : List Stmt) : List Place :=
  (pathWritesBlock own a (some []) (pathWritesBlock own b (some []) (some []) (some [])) (some [])).getD []

mutual
/-- Whether the statement `s` assigns a place of the variable `x` where
`mustWrite` looks for its assignments: at its top, in the branches of
an `if` or in a loop. -/
def assignsTo (x : Name) : Stmt → Bool
  | .assign p _ => (splitPlace p).1 == x
  | .ifElse _ a b => assignsToBlock x a || assignsToBlock x b
  | .whileLoop _ a => assignsToBlock x a
  | _ => false

/-- Whether a statement of the block `b` assigns a place of `x` (`assignsTo`). -/
def assignsToBlock (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => assignsTo x s || assignsToBlock x rest
end

end MojoGrimoire.Elab
