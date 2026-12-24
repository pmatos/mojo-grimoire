import MojoGrimoire.Core.Types
import MojoGrimoire.Core.Syntax

/-!
The names that stand for a conditional expression `a if c else b` (#1753).

Until the types of its two arms are known, a conditional is a call of a
callee that no program can name, with the condition and the arms as its
arguments. When both arms name storage it is then a reference to one of
them: the result of a function that takes both by reference and returns
the one that the condition chooses, declared once for each type.
-/

namespace MojoGrimoire.Core

/-- The callee of the conditional `a if c else b`, whose arguments are `c`,
`a` and `b`, until the types of its arms say what it is. -/
def condCall : Name := "$if"

/-- The callee of the assignment `x := e` in an expression, whose arguments are
`x` and `e` (#1819). Its value is that of `x` after it. -/
def assignCall : Name := "$assign"

/-- The callee that stands for the type written in `ref x: T = e` (#1819): the
value of the `ref` is a call of it with an empty list of `T`s and `e`. -/
def typedRefCall : Name := "$typed"

/-- The start of the names of the hidden variables that hold the values of
conditionals, and what a statement evaluates before one. -/
def condMark : Name := "$cond"

/-- The start of the names of the hidden variables that stand for the `var`
parameters of a call, which an argument is copied or moved into in its turn
among the others. -/
def turnMark : Name := condMark ++ "="

/-- The start of the names of the hidden variables that hold a place, copied or
moved, which is an element of a literal read before another is made. -/
def elementMark : Name := condMark ++ "#"

/-- Whether the place `p` stands for the value that a hidden variable holds
(`condMark`), moved out of it: a value, and no storage that a reference can
name or an assignment change. -/
def isCondValue : Place → Bool
  | .transferred (.var x) => x.startsWith condMark
  | _ => false

/-- The start of the names of the functions that return a reference to one
of two places (`pickName`). -/
def pickMark (fixed : Bool) : Name := if fixed then "$view[" else "$pick["

/-- The name of the function that takes a condition and two places of the
type written `t`, and returns a reference to the one that the condition
chooses. Through the result the place may not change when `fixed`
holds. -/
def pickName (fixed : Bool) (t : String) : Name := pickMark fixed ++ t ++ "]"

/-- The text of the type whose places the function named `f` chooses from,
and whether they are fixed, if it is one (`pickName`). -/
def pickArg? (f : Name) : Option (Bool × String) :=
  [false, true].findSome? fun fixed =>
    if f.startsWith (pickMark fixed) && f.endsWith "]" then
      some (fixed, ((f.drop (pickMark fixed).length).dropEnd 1).toString)
    else none

end MojoGrimoire.Core
