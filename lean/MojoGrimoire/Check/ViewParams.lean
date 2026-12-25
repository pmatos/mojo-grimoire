import MojoGrimoire.Check.Fit
import MojoGrimoire.Check.Loc
import MojoGrimoire.Core.ViewedLiterals

/-!
What a parameter that takes a view accepts (#1225).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the view that `e` gives shows a temporary: a slice of a value that no
place holds and no reference gives. -/
def viewsTemporary (prog : Program) : Expr → CheckM Bool
  | .withDrops e .. | .temp _ e => viewsTemporary prog e
  | .method (.deref _ e) _ _ => do pure ((← locOf prog e).isNone || (← viewsTemporary prog e))
  | .call _ args => args.attach.anyM fun ⟨a, _⟩ => viewsTemporary prog a
  | _ => pure false

/-- The type that the argument `e`, of the type `t`, has for the parameter `prm`: a
list literal that `prm` views fits it (`Param.viewsLiteral`). A view of a
temporary only reads its elements, so it does not fit where `prm` takes a view that changes them. -/
def viewedAs (prog : Program) (fit : Fit) (prm : Param) (e : Expr) (t : Ty) : CheckM Ty := do
  if prm.viewsLiteral e then return prm.ty
  if prm.conv != .mutable && prm.ty matches .listIter _ (.view .changing) then
    if let .listIter u (.view _) := t then
      if ← viewsTemporary prog e then
        throw (fit.misfit (.typeMismatch prm.ty (.listIter u (.view .reading))))
  return t

end MojoGrimoire.Check
