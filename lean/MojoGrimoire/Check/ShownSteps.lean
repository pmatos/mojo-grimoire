import MojoGrimoire.Check.Loc

/-!
What a view shows of the places that it is taken from (#1225): the elements of
a list, the text of a `String` (#1820).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a view of a value of type `t` shows in it (#1225): a list's
elements, an array itself, which holds its elements in place, and what
another view shows, which it adds nothing to, nor does a list of views. A method of a struct or a
function gives a view of the elements of a part that only it knows, `x`. A view
whose type names its origin shows what that origin is. -/
def viewSteps (x : Name) : Ty → List ShapeStep
  | .list (.listIter (.struct "$text") (.view _)) => []
  | .list _ | .string => [.listElem]
  | .struct _ => [.part x, .listElem]
  | .listIter _ (.held _ o) => if o.places.any (·.steps.getLast? == some .element) then [.listElem] else []
  | _ => []

/-- The steps from an owner of the type `t` to its value, which is an element of what the
owner alone holds: another value in the owner invalidates a reference to it (#1822). -/
def ownedSteps (t : Ty) : List ShapeStep := if ownsAlone t then [.listElem] else []

mutual
/-- The steps from what the operands of `e` name to the elements that a
view shows (`viewSteps`): the one that `e` gives, when `view` holds, or else
one that `e` takes, which the reference it gives goes through. The bounds of
a slice are no part of them. -/
def shownSteps (prog : Program) (view : Bool) (x : Name) : Expr → CheckM (List ShapeStep)
  | .method p _ _ =>
    tryCatch (do pure ((if view then viewSteps x else ownedSteps) (← placeTy prog p))) fun _ => pure []
  | .call f args => match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => argSteps prog view x (originRoots os) params args
    | _ => pure []
  | .withDrops e _ _ _ => shownSteps prog view x e
  | _ => pure []

/-- The steps of `shownSteps` that an argument passed to one of the
parameters `os` gives. -/
def argSteps (prog : Program) (view : Bool) (x : Name) (os : List Name) :
    List Param → List Expr → CheckM (List ShapeStep)
  | prm :: prms, a :: args => do
    let rest ← argSteps prog view x os prms args
    if !os.contains prm.name then return rest
    let own ← if isView prm.ty then shownSteps prog true x a
      else pure ((if view then viewSteps x else ownedSteps) prm.ty)
    pure (if own.isEmpty then rest else own)
  | _, _ => pure []
end

/-- The shapes of the elements that the view `e`, held as `x`, shows, given
those of the places it is taken from, `shapes` (#1225, `shownSteps`). -/
def viewShapes (prog : Program) (e : Expr) (shapes : List Shape) (x : Name := "$view") :
    CheckM (List Shape) := do
  let steps ← shownSteps prog true x e
  pure (shapes.map fun (y, s) => (y, s ++ steps))

/-- Whether the views `a` and `b`, or the lists of views, show the same
places, whose indices are not told apart, so that they have one type (#1820). -/
def showsSame (prog : Program) (a b : Expr) : CheckM Bool := do
  let shown (e : Expr) : CheckM (List Shape) := do
    pure ((← viewShapes prog e (← refShapes prog e)).map fun (x, s) => (x, inPlace s))
  pure ((← shown a) == (← shown b))

end MojoGrimoire.Check
