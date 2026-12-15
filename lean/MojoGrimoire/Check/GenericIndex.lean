import MojoGrimoire.Check.GenericLocs

/-!
The locations that the arguments of a method call pass, when one of its
parameters has a generic type: the index of an array's `unsafe_get`
takes any `Indexer`, which Mojo passes by reference and immutably (#912),
and the element of a list's `resize` (`methodLocs`, #910).
`MojoGrimoire.Check.methodCall` checks them for exclusivity
(`checkExclusive`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the method `m` of a value of type `t` takes a generic index
by reference: the `unsafe_get` of an array (`arrayGetName`). -/
def genericIndex (t : Ty) (m : Name) : Bool :=
  t matches .array .. && m == arrayGetName

/-- The parameters `params` of the method `m` of a value of type `t` as
they pass locations: a generic index, which its signature takes `read`,
is passed by reference, so it is located as `ref` is. -/
def indexParams (t : Ty) (m : Name) (params : List Param) : List Param :=
  if genericIndex t m then params.map ({ · with conv := .ref }) else params

/-- The locations that the arguments `args` of the method `m` of a value
of type `t`, of parameters `params`, pass (`locationArgs`), a generic
index among them (`indexParams`), then those of a generic
element (`genericLocs`). -/
def methodArgLocs (prog : Program) (t : Ty) (m : Name) (params : List Param) (args : List Expr) :
    CheckM (List PassedLoc) := do
  let locs ← locationArgs prog (indexParams t m params) args
  pure (locs ++ (← genericLocs prog t m args))

/-- A method with no generic index passes the locations of
`methodLocs`. -/
theorem methodArgLocs_plain (prog : Program) (t : Ty) (m : Name) (params : List Param)
    (args : List Expr) (plain : genericIndex t m = false) :
    methodArgLocs prog t m params args = methodLocs prog t m params args := by
  simp [methodArgLocs, methodLocs, indexParams, plain]

end MojoGrimoire.Check
