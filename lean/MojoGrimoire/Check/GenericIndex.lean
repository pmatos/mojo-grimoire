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

/-- The locations `locs` that the arguments of the method `m` of a value
of type `t` pass: a generic index is passed immutably, so none of them is
lent, even when it may change. -/
def indexLocs (t : Ty) (m : Name) (locs : List PassedLoc) : List PassedLoc :=
  if genericIndex t m then locs.map ({ · with lent := false }) else locs

/-- The locations that the arguments `args` of the method `m` of a value
of type `t`, of parameters `params`, pass (`locationArgs`), a generic
index among them (`indexParams`, `indexLocs`), then those of a generic
element (`genericLocs`). -/
def methodArgLocs (prog : Program) (t : Ty) (m : Name) (params : List Param) (args : List Expr) :
    CheckM (List PassedLoc) := do
  let locs ← locationArgs prog (indexParams t m params) args
  pure (indexLocs t m locs ++ (← genericLocs prog t m args))

/-- A method with no generic index passes the locations of
`methodLocs`. -/
theorem methodArgLocs_plain (prog : Program) (t : Ty) (m : Name) (params : List Param)
    (args : List Expr) (plain : genericIndex t m = false) :
    methodArgLocs prog t m params args = methodLocs prog t m params args := by
  simp [methodArgLocs, methodLocs, indexParams, indexLocs, plain]

/-- A generic index is never lent: it never starts a clash, and the
receiver passed mutably clashes with it when they overlap. -/
theorem indexLocs_not_lent (t : Ty) (m : Name) (locs : List PassedLoc) (generic : genericIndex t m = true) :
    ∀ l ∈ indexLocs t m locs, l.lent = false := by
  intro l mem
  simp only [indexLocs, generic, ↓reduceIte, List.mem_map] at mem
  obtain ⟨_, _, rfl⟩ := mem
  rfl

end MojoGrimoire.Check
