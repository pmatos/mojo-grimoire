import MojoGrimoire.Comptime.Names

/-!
The inline levels that decorators compute, `@inline(e)` (#2048).

The value of `e` is an `InlineLevel` that is known at compile time, once for each
set of values of the parameters in brackets of its function. What stands in the
program that runs is its name. The rule is in `tests/sweep/small-forms/README.md`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- The level that the value `e` of the type `InlineLevel` is, if it is known: its
only field holds the number of one, in the order of the library's declaration. -/
def levelOf? : Expr → Option Name
  | .call "InlineLevel" [.int n] => ["automatic", "always", "nodebug", "never"][n.toNat]?
  | _ => none

/-- The decorator `d` with the name of each level that an argument computes in the
scope `sc`; none when an argument has no known value, as where a parameter in
brackets stands for any, or where the pass that checks every declaration computes
no value yet. An error is that of the declaration in the pass that
checks every declaration (`own`). On a struct (`struct`) nothing is computed, since
it cannot have this decorator. -/
def namedLevels (r : Reader) (sc : Scope) (own struct : Bool) (d : Decorator) : M (Option Decorator) := do
  unless d.name == "inline" && !struct do return some d
  let mut args : List DecoratorArg := []
  for a in d.args.getD [] do
    let .value e := a | args := args ++ [a]
    let read : M (Option Name) := do
      match ← r.meaning sc (.struct "InlineLevel") e with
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
