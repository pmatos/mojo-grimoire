import MojoGrimoire.Check.PassedLoc
import MojoGrimoire.Check.ViewMethods

/-!
Views of what a function's caller may let change (#1225).

In `def f(s: Span[Int, _])` nothing says whether the view may change its elements,
and in `def f(ref xs: List[Int])` nothing says whether `xs` may change. The body may
change neither. When the body passes such a view, or a view of such a parameter, to
a call or an operation, the view counts there as one that may change its elements, so
`print(s[0], s)` is `argumentExclusivity`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the caller decides if what the variable `v` names may change: a `ref`
parameter, or one that takes a view with no written mutability. -/
def VarState.callerDecides (v : VarState) : Bool :=
  let openView := v.ty matches .listIter _ (.view .inferred) && !isTextSpan v.ty
  match v.access with
  | .refParam => !isView v.ty || openView
  | .readOnly => openView
  | .alias _ shapes _ _ => openView && shapes.all (·.1 == v.name)
  | _ => false

/-- Whether a view of the places `os`, which may change its elements when `changes`
holds, counts as one that may, given the variables in scope. -/
def mayShowChange (vars : List VarState) (os : List Place) (changes : Bool) : Bool :=
  changes || os.any fun o =>
    (vars.find? (·.name == (splitPlace o).1)).any (·.callerDecides)

/-- The location `l`, passed to the parameter `prm` as a view, or as a reference,
that `found` describes: the places it names and whether it may change them. -/
def PassedLoc.asView (l : PassedLoc) (prm : Param) (vars : List VarState)
    (found : Option (List Place × Bool)) : PassedLoc :=
  { l with
    conv := viewConv prm (found.any fun (os, changes) => mayShowChange vars os changes)
    misfit := viewMisfit prm (found.any (·.2))
    captured := isCapturedName prm.name }

end MojoGrimoire.Check
