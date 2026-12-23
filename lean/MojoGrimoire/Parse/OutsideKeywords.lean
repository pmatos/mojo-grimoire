import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Turns
import MojoGrimoire.Core.Formal
import MojoGrimoire.Core.Keywords

/-!
The uses of arguments given by keyword, and of the markers of parameters,
that are outside the subset (#1740).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- An argument given by keyword to a function of the standard library, whose
parameters the model does not name (#1740). -/
def outsideKeyword (x : Name) : String := s!"the keyword argument `{x}` of a standard library call"

/-- A subscript with several indices, or with one that only its name gives,
where the model reads its place and calls no method (#1740), or a type that
stands as a value where no code of compile time takes it (#1946). -/
def indicesOutside (f : Name) : Option String :=
  if f == indicesCall then some "a subscript with several indices or a keyword, used as a place"
  else if f == typeCall then some "a type used as a value" else none

/-- A call of a function value whose arguments, given by keyword, are
evaluated in another order than that of the parameters (`turnedCallee`,
#1740), when `value` says that `f` names one. -/
def turnsOutside (value : Bool) (f : Name) : Option String :=
  if !value || (calleeTurns f).1.isEmpty then none else
    some "keyword arguments of a function value with an effect, out of the order of the parameters"

/-- The use as a value of the function `f`, when it has a default value that
a function type does not hold (`defaultText?`, #1740). -/
def functionValueOutside (prog : Program) (f : Name) : Option String :=
  if (prog.defaults.lookup f).any (·.any fun (_, e) => (defaultText? e).isNone) then
    some "a function with a default value other than a literal, used as a value"
  else none

end MojoGrimoire.Parse
