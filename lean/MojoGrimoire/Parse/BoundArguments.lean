import MojoGrimoire.Parse.Monad
import MojoGrimoire.Check.PointerTypes
import MojoGrimoire.Check.PointerConvert
import MojoGrimoire.Core.Library
import MojoGrimoire.Print.Type

/-!
A type in the brackets of another one, or of a function, that leaves out an origin (#2509).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type `t` of a pointer, a view or a struct with origin parameters where it is read, written as `text`. An argument in
brackets has to give each origin, `List[V[o]]`. Only in the type of a parameter may `_` leave one to what is
passed, `xs: List[V[_]]`, and the name alone may not even there (`named`, #2509). -/
def boundArgument (t : Ty) (text : String := Print.tyText t) (named : Bool := false) : P Ty := do
  let st ← get
  if !st.bracketed || st.library || !leavesOrigin t || (st.ofParameter && !named) then return t
  return unboundTy text

/-- The type `t` in the brackets of `size_of[T]` and `align_of[T]`, hidden when it leaves out an origin (#2509). -/
def layoutArgument (st : PState) (t : Ty) : Ty :=
  if !st.library && (leavesOrigin t || t == textSpan) then unboundTy (Print.tyText t) else t

end MojoGrimoire.Parse
