import MojoGrimoire.Check.State
import MojoGrimoire.Core.Slice

/-!
The parts of a slice that fit no getter (#1225). A start or an end is an
`Optional[Int]`, which no list literal initializes, and a step an `Int`,
which no `Optional[Int]` does. The compiler reports that no initializer
fits such a part, once the other parts fit; else no getter fits. An array
has a single getter that takes a slice, so there a part that does not fit
is one that no initializer fits. A step that is a number is taken for an
index, as `expectArg` says.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The misfit of the parts of the slice that the method name `m` is, of a
value of type `t`, with the arguments `args`, whose types `typeOf` finds from
their forms: that of a part that is marked as fitting no getter, or, for an
array, of any part. A literal of `Int`s and an optional step are
`noMatchingInit` beside parts that fit; any other such part leaves no getter
that fits, `noMatchingMethod`, but on an array. -/
def sliceMisfit (t : Ty) (typeOf : Expr → CheckM (Option Ty)) (m : Name) (args : List Expr) :
    CheckM (Option CheckError) := do
  let some s := sliced m | pure none
  let single := t matches .array ..
  let marked := s.parts.contains .unfit
  unless marked || single do return none
  let fits (e : Expr) : CheckM Bool := do
    pure (match ← typeOf e with
    | none | some .int | some .noneType | some .unknown | some (.struct "Optional[Int]") => true
    | _ => false)
  let each ← (args.zip (s.written.map (·.1))).mapM fun (a, part) => match part != "step", a with
    | true, .list _ [] => pure false
    | true, .list _ es => es.allM fun e => do
      pure (match ← typeOf e with | none | some .int => true | _ => false)
    | _, _ => fits a
  let all := each.all id
  if single then
    pure (if all && !args.any (· matches .list ..) then none else some (.noMatchingInit .int))
  else pure (some (if all then .noMatchingInit .int else .noMatchingMethod (getterName m)))

end MojoGrimoire.Check
