import MojoGrimoire.Check.Env
import MojoGrimoire.Core.Keywords
import MojoGrimoire.Core.Library

/-!
How a program says how much memory it asks for (#1822): `Layout[T](length=n)`,
or `count=n`, and in braces, `{length = n}`, where the type is known.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What stands for `{length = n}`, and for any other names in braces, until its type is
known. -/
def layoutCall : Name := "$layout"

/-- The number of places that the arguments of a request for memory ask for,
by the name `length` or `count`. Any other arguments fit no initializer. -/
def layoutLength? (args : List Expr) : Option Expr :=
  match args.map splitKeyword with
  | [(some "length", e)] | [(some "count", e)] => some e
  | _ => none

end MojoGrimoire.Parse
