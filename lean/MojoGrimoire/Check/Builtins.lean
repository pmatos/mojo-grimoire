import MojoGrimoire.Check.Members
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Check.RangeMethods

/-!
Which names of a program are those of the standard library's prelude, and the
results of its `iter` and `next`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the name `x` is one of the standard library's prelude
(`preludeNames`) that the program does not hide with a struct or a function
of its own. Such a struct or function is the declaration that the name
finds instead, and `declarationTarget` (`MojoGrimoire.Check.Target`)
reports an assignment to it as `immutablePlace` too (#431). The checker
also needs that no variable in scope has that name. -/
def builtinName (prog : Program) (x : Name) : Bool :=
  preludeNames.contains x && (findStruct prog x).isNone && (findFun prog x).isNone

/-- Whether a call of `f` is one of the standard library's `range`: `f` is
`range`, and the program declares no struct and no function of that name
(#121). The checker also needs that no variable in scope has that name. -/
def builtinRange (prog : Program) (f : Name) : Bool :=
  f == "range" && builtinName prog f

/-- A standard iterator function that the program does not declare.
As with `range`, a local binding can still hide it. -/
def builtinIteration (prog : Program) (f : Name) : Bool :=
  (f == "iter" || f == "next") && builtinName prog f

/-- The result of a standard iterator function applied to a range.
`iter` keeps its type. `next` gives one element. -/
def iterationResult (f : Name) (t : Ty) : Option Ty := do
  let r ← rangeType? t
  let method := if f == "next" then "__next__" else "__iter__"
  return (← rangeMethod r method 0).result

/-- A scalar, a vector or `None` is never an iterator. Other iterables have
their own rules, such as a list's (#1214). -/
def iterationMisfit : Ty → Bool
  | .num _ | .bool | .noneType => true
  | t => t.lanes?.isSome

/-- Whether the program declares no struct and no function named `print`,
so that a call of `print` on a line of its own is the `print` statement,
unless a variable in scope has that name. A struct or a function of that
name hides the standard library's `print`, as for `range` (#244). -/
def builtinPrint (prog : Program) : Bool :=
  builtinName prog "print"

end MojoGrimoire.Check
