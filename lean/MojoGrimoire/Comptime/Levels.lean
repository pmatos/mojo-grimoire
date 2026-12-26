import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Core.Conventions

/-!
The inline levels that decorators compute, `@inline(e)` (#2048).

The value of `e` is an `InlineLevel` that is known at compile time, once for each
set of values of the parameters in brackets of its function. What stands in the
program that runs is its name. The rule is in `tests/sweep/small-forms/README.md`.
The value of `abi(e)`, a `CallingConvention`, is known in the same way (#1907).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- The level that the value `e` of the type `InlineLevel` is, if it is known: its
only field holds the number of one, in the order of the library's declaration. -/
def levelOf? : Expr → Option Name
  | .call "InlineLevel" [.int n] => ["automatic", "always", "nodebug", "never"][n.toNat]?
  | _ => none

/-- The convention that the value `e` is, if it is known (`conventionValue?`). -/
def conventionOf? : Expr → Option Name
  | .call "CallingConvention" [.int n, _] => some (if n == 1 then "c" else "mojo")
  | _ => none

/-- The expression `e` where a value of the type named `T` is expected: `.x` is its member
`T.x`, also in the arms of a conditional (`MojoGrimoire.Parse.startedBy`). -/
def memberOperand (T : Name) : Expr → Expr
  | .call f [c, a, b] =>
    if f == condCall then .call f [c, memberOperand T a, memberOperand T b] else Parse.startedBy T (.call f [c, a, b])
  | e => Parse.startedBy T e

/-- How many constants in a row, each of which names the next, `conventionOperand` follows. -/
def conventionSteps : Nat := 100

/-- The value `e` of `abi(e)` in the program `prog`, where a literal that names a convention
is converted to it: one that is written, that a condition chooses, or that a constant
declared without a type holds. A `StaticString` converts to none. -/
def conventionOperand (prog : Program) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .str text => (conventionValue? text).getD e
    | .call f [c, a, b] => if f == condCall then .call f [c, conventionOperand prog n a, conventionOperand prog n b] else e
    | .place (.var x) =>
      match (prog.constants.find? fun c => c.owner.isNone && c.name == x && c.ty == .unknown).bind (·.value) with
      | some v => if v matches .str _ | .place (.var _) then conventionOperand prog n v else e
      | none => e
    | e => e

/-- What stands for the value `e` of `abi(e)` in the scope `sc`, with the errors as in
`namedLevels`. The type of the function needs it, so the pass that checks every
declaration, where a struct that a constant holds stands for an unknown value, computes
it as the program that runs does. -/
def namedConvention (r : Reader) (sc : Scope) (own : Bool) (e : Expr) : M (Option DecoratorArg) := do
  let e := memberOperand conventionName (conventionOperand (← get).source conventionSteps e)
  let mismatch : Check.CheckError := .typeMismatch (.struct conventionName) .unknown
  -- The value, and whether it stands for an error.
  let read : M (Expr × Bool) := do
    match ← r.meaning sc (.struct conventionName) e with
    | .value v t => do
      if t == .unknown then addExtra (.expr v)
      if v matches .str _ then reject sc mismatch
      pure (v, t == .unknown)
    | _ => reject sc mismatch
  if !own then
    let some x := conventionOf? (← read).1 | outside "an `abi` that is not known"
    return some (.level x)
  let wrong ← caught (do pure (← read).2) fun e => do
    addExtra (.expr (.call (← marked (if e matches .invalidType _ then mismatch else e)) []))
    pure true
  if wrong then return none
  match read.run { ← get with checking := false, computed := [] } with
  | .ok ((v, _), _) =>
    let some x := conventionOf? v | outside "an `abi` that is not known"
    pure (some (.level x))
  | .error _ => pure none

/-- The decorator `d` with the name of each level that an argument computes in the
scope `sc`; none when an argument has no known value, as where a parameter in
brackets stands for any, or where the pass that checks every declaration computes
no value yet. An error is that of the declaration in the pass that
checks every declaration (`own`). On a struct (`struct`) nothing is computed, since
it cannot have this decorator. -/
def namedLevels (r : Reader) (sc : Scope) (own struct : Bool) (d : Decorator) : M (Option Decorator) := do
  if let (true, some (.value e :: raises)) := (d.name == abiDecorator, d.args) then
    let a ← namedConvention r sc own e
    if a matches some (.level "c") && !raises.isEmpty then outside "an `abi(\"C\")` function that is marked `raises`"
    return a.map fun a => { d with args := some [a] }
  unless d.name == "inline" && !struct do return some d
  let mut args : List DecoratorArg := []
  for a in d.args.getD [] do
    let .value e := a | args := args ++ [a]
    let read : M (Option Name) := do
      match ← r.meaning sc (.struct "InlineLevel") (memberOperand "InlineLevel" e) with
      | .value v _ => pure (levelOf? v)
      | _ => reject sc (.typeMismatch (.struct "InlineLevel") .unknown)
    let x ← if !own then read else caught read fun e => do
      addExtra (.expr (.call (← marked e) []))
      pure none
    match x with
    | some x => args := args ++ [.level x]
    | none => if own || (← get).checking then return none else outside "a level of inlining that is not known"
  pure (some { d with args := d.args.map fun _ => args })

end MojoGrimoire.Comptime
