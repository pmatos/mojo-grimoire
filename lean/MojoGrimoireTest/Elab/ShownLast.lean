import MojoGrimoire.Elab.Temps

/-!
The work of ordering hidden variables for the nested sums of #305.
Count the same operation as the call rule at each step and compare
the result and allocation growth with the public expression walk.
-/

namespace MojoGrimoireTest.Elab.ShownLast

open MojoGrimoire.Core MojoGrimoire.Elab

private def view (i : Nat) : Expr :=
  .method (.deref "origin" (.temp (tempName i) (.list (.list .int) []))) "view" []

private def earlier : Temps := (4, [(3, .int), (2, .list .int), (1, .bool), (0, .list .int)])

#guard (countedShownLast [] [] earlier).value == earlier
#guard (countedShownLast [] [.temp "%0" (.int 0)] earlier).value == earlier
#guard (countedShownLast [1, 0] [view 0, .withDrops (view 2) [] [] []] earlier).value ==
  (4, [(0, .list .int), (2, .list .int), (3, .int), (1, .bool)])
#guard (countedShownLast [] [view 2, view 2] earlier).value ==
  (4, [(2, .list .int), (2, .list .int), (3, .int), (1, .bool), (0, .list .int)])

private def point := Ty.struct "P"

private def prog : Program :=
  let same : FunDecl := ⟨"same", [⟨.ref, "x", point⟩], point,
    [.ret (some (.place (.var "x")))], some ["x"], false⟩
  { structs := [], funs := [same] }

private def operand (named : Bool) (i : Nat) : Expr :=
  if named then .place (.var s!"v{i}") else .call "P" [.int 1]

/-- At each level, same borrows the previous sum. The first call
borrows a variable. The old final filter visited every hidden cell
even on an empty list of literal views. Include the constructor call
on the right when the operand is a temporary. -/
private def cost (named : Bool) (n : Nat) : IO (Nat × Nat × Nat) := do
  let mut src := Expr.place (.var "a")
  let mut out := src
  let mut acc : Temps := (0, [])
  let mut old := 0
  let mut work := 0
  for i in [:n] do
    let wrapped := wrapTemp prog [] (some point) src out acc
    let call := countedShownLast [] [wrapped.1] wrapped.2
    acc := call.value
    work := work + call.work
    old := old + wrapped.2.2.length
    if !named then
      let ctor := countedShownLast [] [.int 1] acc
      old := old + acc.2.length
      acc := ctor.value
      work := work + ctor.work
    let rhs := operand named i
    src := .binary .add (.call "same" [src]) rhs
    out := .binary .add (.call "same" [wrapped.1]) rhs
  let start ← IO.getNumHeartbeats
  let actual := tempExpr prog [] (0, []) src
  unless actual.2.1 + 1 == n do throw (IO.userError "wrong number of hidden variables")
  let stop ← IO.getNumHeartbeats
  unless actual == (out, acc) do throw (IO.userError "hidden variables out of order")
  return (old, work, stop - start)

#eval do
  for named in [true, false] do
    let _ ← cost named 4
    let (a, c, e) ← cost named 128
    let (b, d, f) ← cost named 256
    unless a > 0 && b ≥ 3 * a && c > 0 && d > c && d < 3 * c && e > 0 && f > e && f < 3 * e do
      throw (IO.userError s!"named {named}: scan {a} → {b}, work {c} → {d}, allocations {e} → {f}")

end MojoGrimoireTest.Elab.ShownLast
