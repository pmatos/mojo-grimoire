import MojoGrimoireGen.Full.Numbers
import MojoGrimoire.Print.Source

/-!
The compile-time code of the generator over the whole subset (#2046, #1814).

A program may declare constants in its file, `comptime C0: Int = 7`, and in a
function, `comptime k3 = C0 + 1`. A function may take values in brackets,
`def f[n0: Int, n1: Bool](…)`, which every call gives, `f[2, C1](…)`; they are
constants in its body. `comptime if` chooses a block by a test of constants,
and `comptime for` repeats its block for each number of a small range.

A constant stands wherever a leaf of its type may. It is no variable: it
counts as nothing that the statement reads, so a test that must read a
variable (`readingTest`) does not take it for one. Its type is `Int` or `Bool`,
written in the file, so that a number computed with it wraps as that of a
variable does. A value that a call gives and the bounds of a range are small.

No `break`, `continue` or `return` leaves a `comptime for`. Left out are structs
with values in brackets, constants of other types, and claims after `where`.
Three likely compiler bugs keep more out: a `comptime if` or `comptime for` in
a `finally`, and in a `comptime if` the conversion of a `Bool` or a text to an
integer and the comparison of a slice with a list (`issue-1814-comptime-in-finally`,
`issue-1814-untaken-conversion` and `issue-1814-untaken-comparison-crash` in
`docs/conformance/compiler-bugs/`). Two gaps of the model do too: a constant as a key
of a dictionary comprehension (`comp_key_*` in `tests/sweep/comptime/`) and
arguments by keyword in the `range` of a `comptime for` (`range_*` in
`tests/sweep/comptime-if/`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire MojoGrimoire.Core MojoGrimoireGen

/-- One of the constants in scope of the type `t`, or, if `small`, of those
that are small. -/
def constOf (t : Ty) (small : Bool := false) : GC (Option Expr) := do
  let cs := (← get).consts.filter fun k => k.ty == t && (!small || k.small)
  pure ((← choose? cs).map fun k => .place (.var k.name))

/-- A small number that the compiler knows: a literal from 0 to 4, or a
constant. -/
def smallConst : GC Expr := do
  if ← lift (chance 1 2) then if let some e ← constOf .int true then return e
  pure (.int (← lift (below 5)))

/-- A test of constants alone. -/
def constTest : GC Expr := do
  let compared : GC Expr := do
    let a := (← constOf .int).getD (.int 3)
    let op ← lift (pick [BinOp.lt, .le, .gt, .ge, .eq, .ne] .lt)
    pure (.binary op a (.int (← lift (between 0 5))))
  let one : GC Expr := do
    let some b ← constOf .bool | compared
    if ← lift (chance 1 3) then return .unary .not b
    if ← lift (chance 1 2) then compared else pure b
  if ← lift (chance 1 4) then
    return .binary (← lift (pick [.and, .or] .and)) (← one) (← one)
  one

/-- What a constant of the type `t` stands for, made of literals and the
constants before it, and whether it is small. -/
def constValue (t : Ty) : GC (Expr × Bool) := do
  if t == .bool then
    if (← get).consts.isEmpty then return (.bool (← lift (chance 1 2)), false)
    return (← constTest, false)
  let some a ← constOf .int | do
    if ← lift (chance 1 2) then return (.int (← lift (below 5)), true)
    return (.int (← lift Scalar.intLit), false)
  let op ← lift (pick [BinOp.add, .sub, .mul] .add)
  pure (.binary op a (.int (← lift (between 1 9))), false)

/-- Declares the constant `x` of the type `t`. -/
def declareConst (x : Name) (t : Ty) (small : Bool) : GC Unit :=
  modify fun c => { c with consts := { name := x, ty := t, small } :: c.consts }

/-- One or two declarations `comptime k = e` at the start of a function. -/
def localConsts : GC (List Stmt) := do
  (List.range (← lift (between 1 2))).mapM fun _ => do
    let t ← lift (pick [Ty.int, .int, .bool] .int)
    let (e, small) ← constValue t
    let k ← lift (fresh "k")
    declareConst k t small
    -- Without a type, a literal would be an exact number.
    let written ← if e matches .int _ then pure t else lift (pick [t, .unknown] t)
    pure (.decl s!"$comptime {k}" written (some e))

/-- The constants of the file. -/
def fileConsts : GC (List CtConst) := do
  (List.range (← lift (between 1 3))).mapM fun i => do
    let t ← lift (pick [Ty.int, .int, .bool] .int)
    let (e, small) ← constValue t
    declareConst s!"C{i}" t small
    pure { owner := none, name := s!"C{i}", sig := {}, ty := t, value := some e, before := 0 }

/-- The callee `f[e, …]` of a function with the values `vs` in brackets. -/
def withValues (f : Name) (vs : List (Name × Ty)) (args : List Expr) : GC Expr := do
  let es ← vs.mapM fun (_, t) => if t == .int then smallConst else constTest
  match es with
  | [e] => pure (.callValue .unknown (.place (.index (.var f) e)) args)
  | _ => pure (.call (f ++ "[" ++ ", ".intercalate (es.map (Print.exprText 0)) ++ "]") args)

end MojoGrimoireGen.Full
