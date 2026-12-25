import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Core.TextLayout

/-!
A function of the program named as a value: its type, and the type it
converts to where a value of a function type is expected.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of the function `f` of the program used as a value
(`funTy`), which instantiates `f` as a call of it does. The layout of a
`print`, which is no function, stands for a literal (`TextLayout.mark`). A C
function has no type but where it is called (#1907). The name of several
functions, none of which is chosen (`ambiguousName`), is `ambiguousCall`, and an
instance that the program lacks its `instanceError`. -/
def funRefTy (prog : Program) (f : Name) : CheckM Ty := do
  if isLayout f then return .str ""
  if (foreignFunction? f).isSome then return .unknown
  if isAmbiguousName f then throw (.ambiguousCall (markedBaseName f))
  let some fd := findFun prog f | throw ((instanceError prog f).getD (.unknownVariable f))
  instCall prog f
  pure (funTy prog fd)

/-- Whether `e` is the name of several functions, none of which is chosen: as
an argument it has no error of its own, since its parameter's type may choose
one. -/
def unsettled : Expr → Bool
  | .funRef f => isAmbiguousName f
  | _ => false

/-- Rejects the name `e` of a function whose type parameters are not given where
a value is kept: it is not one until they are (#1597). -/
def rejectOpen (prog : Program) (e : Expr) : CheckM Unit := do
  if let .funRef f := e then if (prog.generics.lookup f).isSome then throw (.arityMismatch f 1 0)

/-- The type of the value `e` where a value of the type `t` is expected,
given `value`, its check: a function of the program named as a value
converts to `t` when its type converts to it (`nameConverts`), one of several
functions of a name, none of which is chosen, fits no `t` but a type parameter,
which tells nothing of it (`ambiguousCall`), one with type
parameters is no value yet (`rejectOpen`), and any other
value has the type `value` gives. A C function is of the type of the call
of it. -/
def valueAt (prog : Program) (t : Ty) (e : Expr) (value : CheckM Ty) : CheckM Ty :=
  match e with
  | .funRef f => do
    let parameter := match t with | .struct s | .list (.struct s) => isArchetype prog s | _ => false
    if isAmbiguousName f && !(t matches .unknown) && !parameter then throw (.typeMismatch t .unknown)
    let u ← funRefTy prog f
    if nameConverts u t then rejectOpen prog e
    pure (if nameConverts u t || (foreignFunction? f).isSome then t else u)
  | _ => value

/-- The type of the function `f` of the program named as a value, which
an assignment to the place `target`, when there is one, converts to the
place's type as `valueAt` says. -/
def funRefAt (prog : Program) (f : Name) : Option Place → CheckM Ty
  | some q => do valueAt prog (← placeTy prog q) (.funRef f) (funRefTy prog f)
  | none => funRefTy prog f

theorem valueAt_of_ne {prog : Program} {t : Ty} {e : Expr} {value : CheckM Ty}
    (h : ∀ f, e ≠ .funRef f) : valueAt prog t e value = value := by
  cases e <;> simp_all [valueAt]

end MojoGrimoire.Check
