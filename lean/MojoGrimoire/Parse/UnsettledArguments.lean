import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Core.Raising
import MojoGrimoire.Check.FunValue
import MojoGrimoire.Parse.ReferenceArguments

/-!
The name of several functions given to a function of the library (#1597).

A parameter that takes its type from the argument cannot tell which function is
meant, so the name has no meaning there. Of a function that the library has
several times, one that takes the arguments before the name is looked for
first, and none fits.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The functions and types of the library whose first parameter takes its type
from the argument, or that have several forms with one. -/
def takesAnyFirst : List Name :=
  ["abs", "divmod", "hash", "iter", "ascii", "sqrt", "floor", "ceil", "trunc", "assert_true", "assert_false", "assert_not_equal",
   "Bool", "Error", "List", "Optional", "Span", "ArcPointer", "OwnedPointer"]

/-- The functions and types of the library that have several forms with two
parameters or more, none of which takes a function second. -/
def takesNoneSecond : List Name :=
  ["max", "min", "range", "round", "assert_equal", "String", "SIMD", "zip"]

/-- The functions of the library whose first parameter changes its argument. -/
def changesFirst : List Name := ["swap", "next"]

/-- What stands for the call of `f` with the inferred arguments `args`, when one of
them is the name of several functions and `f` is of the library: the error of the
call. A `raise` inside `try` leaves the name with no meaning. -/
def TyEnv.unsettledCall? (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  -- An assert has the place of its call with its name.
  let (_, f) := givenNames f
  let raises := f == raiseCallee && env.errors.guarded
  let g := (f.takeWhile (· != '[')).toString
  -- Where no declaration fits whatever the arguments are, the name has no error of its own.
  if isNoMatchName f && args.get.any (unsettled ·.1) then
    return (.call f ((args.get.filter (!unsettled ·.1)).map (·.1)), none)
  -- What stands in a hole of a t-string is an argument of the t-string (`TyEnv.printArgs`).
  guard !(g == "String" && (splitLayout (args.get.map (·.1))).1.isSome)
  guard (raises || (takesAnyFirst ++ takesNoneSecond ++ changesFirst).contains g &&
    (builtinName prog g || prog.imported.contains g))
  let i ← args.get.findIdx? fun r => unsettled r.1 && !isReference r
  let .funRef h ← (args.get[i]?).map (·.1) | none
  -- The name is no place that can change, as a number is none.
  if i == 0 && changesFirst.contains g then return (.call f (.int 0 :: (args.get.drop 1).map (·.1)), none)
  if takesNoneSecond.contains g && (i == 1 || ["String", "zip"].contains f && args.get.length > 1) then
    return (.call (noMatchName f) [], none)
  guard (i == 0 && (raises || takesAnyFirst.contains g))
  return (.call h [], none)

/-- The element `r` of a literal beside others whose types are not expected: the
name of several functions has no meaning there. -/
def unsettledElement (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.1 with
  | .funRef f => if isAmbiguousName f && !isReference r then (.call f [], none) else r
  | _ => r

/-- Whether the element `e` of a literal is an `unsettledElement`. -/
def namesSeveral : Expr → Bool
  | .call f [] => isAmbiguousName f
  | _ => false

end MojoGrimoire.Parse
