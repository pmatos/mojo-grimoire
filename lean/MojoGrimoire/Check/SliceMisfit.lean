import MojoGrimoire.Check.State
import MojoGrimoire.Core.Slice

/-!
A list literal as the start or the end of a slice (#1225). Such a bound is
an `Optional[Int]`, which no literal initializes, so the compiler reports
that no initializer fits it, once the other parts fit; else no getter fits.
A literal step is an `Int`, checked as any argument is.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The misfit of a list literal among the bounds of the slice that the
method name `m` is, with the arguments `args`, whose types `typeOf` finds
from their forms. A literal of `Int`s beside parts that fit is
`noMatchingInit`; any other literal bound, or a part that does not fit
beside it, leaves no getter that fits, `noMatchingMethod`. -/
def sliceMisfit (typeOf : Expr → CheckM (Option Ty)) (m : Name) (args : List Expr) :
    CheckM (Option CheckError) := do
  let some s := sliced m | pure none
  let parts := args.zip (s.written.map (·.1))
  unless parts.any (fun (a, part) => part != "step" && a matches .list ..) do return none
  let fits (e : Expr) : CheckM Bool := do
    pure (match ← typeOf e with
    | none | some .int | some .noneType | some .unknown => true
    | _ => false)
  let each ← parts.mapM fun (a, part) => match part != "step", a with
    | true, .list _ [] => pure false
    | true, .list _ es => es.allM fun e => do
      pure (match ← typeOf e with | none | some .int => true | _ => false)
    | _, _ => fits a
  pure (some (if each.all id then .noMatchingInit .int else .noMatchingMethod (getterName m)))

/-- Arguments that are no list literals leave the slice no misfit of this
kind. -/
theorem sliceMisfit_plain (typeOf : Expr → CheckM (Option Ty)) (m : Name) (args : List Expr)
    (plain : ∀ a ∈ args, (a matches .list ..) = false) : sliceMisfit typeOf m args = pure none := by
  unfold sliceMisfit
  cases sliced m with
  | none => rfl
  | some s =>
    have none : (args.zip (s.written.map (·.1))).any
        (fun (a, part) => part != "step" && a matches .list ..) = false := by
      rw [List.any_eq_false]
      intro pair mem
      simp [plain _ (List.of_mem_zip mem).1]
    simp only [none, Bool.false_eq_true, ↓reduceIte]

end MojoGrimoire.Check
