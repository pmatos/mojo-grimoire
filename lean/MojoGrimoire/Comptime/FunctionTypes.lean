import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.FunctionTraits

/-!
The types of functions where a type is read at compile time, with the type of the
errors that they raise (#1918).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The error of the trait `t` of the function type `u` (`traitType?`) where a type is
needed. A name in it that nothing declares is the first error. -/
def refuseTrait {α : Type} (r : Reader) (sc : Scope) (t u : Ty) : M α := do
  if let some x := unknownIn (← get) (← r.ty sc u) then reject sc (.unknownVariable x)
  reject sc (.typeMismatch t .unknown)

/-- The type of a function that takes `ps`, gives a `u` and raises a `raised`, if that
is given and is no `Error`. -/
def functionTy (r : Reader) (sc : Scope) (raised : Option Ty) (ps : List (Option Name × Conv × Ty)) (u : Ty)
    (effect : Effect) : M Ty := do
  let ps := (raised.filter (· != errorType)).elim (FnParams.ofList ps) (FnParams.ofList ps).raising
  pure (.fn ps (← r.ty sc u) effect)

end MojoGrimoire.Comptime
