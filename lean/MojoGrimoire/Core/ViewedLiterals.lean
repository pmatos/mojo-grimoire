import MojoGrimoire.Core.Program

/-!
List literals that a call passes as they are to a parameter that takes a view
(#1225).

In `f([x], g(x))` the list `[x]` is made once every argument is evaluated. When
`f` takes a view, the call shows the whole of that list to it, and the list
dies as any other temporary of the call does.
-/

namespace MojoGrimoire.Core

/-- Whether a list of the type `t` is given to a parameter of the type `exp`,
a view of its elements that does not change them. -/
def viewsList (t exp : Ty) : Bool :=
  match t, exp with
  | .list u, .listIter v (.view k) => u == v && k != .changing
  | _, _ => false

/-- Whether the argument `e` is a list literal that the parameter `prm` views,
which may fill a hidden variable. -/
def Param.viewsLiteral (prm : Param) : Expr → Bool
  | .list t _ | .withDrops (.list t _) _ _ _ => viewsList t prm.ty
  | .temp _ e => prm.viewsLiteral e
  | _ => false

end MojoGrimoire.Core
