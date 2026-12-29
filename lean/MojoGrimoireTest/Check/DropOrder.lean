import Lean.Compiler.IR.EmitUtil
import MojoGrimoire.Check.Instantiate

/-!
Destruction order at instantiation, including repeated places and the
hidden names that disappear only after collection (#305).
-/

namespace MojoGrimoireTest.Check.DropOrder

open MojoGrimoire.Core MojoGrimoire.Check

private def dropped (x : Name) : Expr := .withDrops (.int 0) [] [] [.var x]

private def receiver : Place := .index (.deref "root" (dropped "root")) (dropped "index")

private def nested : Expr :=
  .withDrops (.method receiver "f" [.callValue .unknown (dropped "callee")
    [.temp "%0" (dropped "%0"), .binary .add (dropped "x") (dropped "y")]])
    [.var "pre"] [.var "early"] [.var "x"]

#guard stmtDrops (.assign receiver nested) ==
  ["root", "index", "root", "index", "callee", "%0", "x", "y", "pre", "early", "x"].map Place.var
#guard keptDrops (stmtDrops (.print [nested, dropped "last"])) ==
  ["root", "index", "callee", "x", "y", "pre", "early", "x", "last"].map (Stmt.drop ∘ Place.var)

-- Repeated append can reuse list cells. Its allocations can grow linearly
-- even as it walks a quadratic number of cells. Follow the compiled calls
-- from the statement to each suffix walk. For each replacement, use a
-- caller from the original mutual recursion in Change as a negative control.
open Lean IR in
run_meta do
  let env ← getEnv
  let some site := findEnvDecl env ``withDropStmt | throwError "withDropStmt is not compiled"
  unless (collectUsedDecls env [site]).contains ``stmtDrops do
    throwError "expected withDropStmt to collect the drops with stmtDrops"
  for (original, replacement, walk, control) in [
      (``exprDrops, ``DropOrder.fromExpr, ``DropOrder.expr, ``exprsDrops),
      (``placeDrops, ``DropOrder.fromPlace, ``DropOrder.place, ``exprDrops),
      (``exprsDrops, ``DropOrder.fromArgs, ``DropOrder.args, ``exprDrops)] do
    for (caller, expected, forbidden) in [
        (``stmtDrops, replacement, original),
        (replacement, walk, original),
        (control, original, replacement)] do
      let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
      let used := collectUsedDecls env [decl]
      unless used.contains expected && !used.contains forbidden do
        throwError "expected {caller} to call {expected} and avoid {forbidden}"

/-- Each nested call adds one drop. Build the tree and the groups in expected
order before measuring the statement entry used by instantiation. -/
private def cost (hidden : Bool) (n : Nat) : IO Nat := do
  let names := (List.range n).map fun i => if hidden then tempName i else s!"v{i}"
  let groups := names.map fun x => [Place.var x]
  let e := groups.foldl (fun a post =>
    Expr.withDrops (.call "add" [.call "same" [a], .int 1]) [] [] post) (.int 0)
  let s := Stmt.decl "r" (.struct "P") (some e)
  let start ← IO.getNumHeartbeats
  let ps := stmtDrops s
  unless ps.length == n do throw (IO.userError "lost a drop")
  let stop ← IO.getNumHeartbeats
  -- Keep the source lists shared through the measurement.
  unless ps == groups.flatten do throw (IO.userError "incorrect drop order")
  return stop - start

#eval do
  for hidden in [true, false] do
    let _ ← cost hidden 4
    let a ← cost hidden 128
    let b ← cost hidden 256
    IO.println s!"hidden {hidden}: statement drop allocations {a} → {b}"
    unless a > 0 && b > a && b < 3 * a do
      throw (IO.userError s!"hidden {hidden}: statement drop allocations {a} → {b}")

end MojoGrimoireTest.Check.DropOrder
