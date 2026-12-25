import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Core.TextLayout

/-!
A function of the program named as a value: its type, and the type it
converts to where a value of a function type is expected.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name that the method `m` of a value has where it is not called: it is
no value before something chooses what it is, as the name of several functions
is not (`ambiguousName`). The name starts with a period, and with two when the
value has several methods named `m`. -/
def methodReference (only : Bool) (m : Name) : Name := ambiguousName ((if only then "." else "..") ++ m)

/-- The error of the method that `f` stands for (`methodReference`), if it stands
for one, where nothing chooses what it is: the only method of a name is a closure
over its owner (`unsupportedBoundMethod`), and one of several is `ambiguousCall`. -/
def referenceError? (f : Name) : Option CheckError :=
  let m := markedBaseName f
  if !isAmbiguousName f || !m.startsWith "." then none
  else if m.startsWith ".." then some (.ambiguousCall (m.drop 2).toString)
  else some (.unsupportedBoundMethod (m.drop 1).toString)

/-- The type of the function `f` of the program used as a value
(`funTy`), which instantiates `f` as a call of it does. The layout of a
`print`, which is no function, stands for a literal (`TextLayout.mark`). A C
function has no type but where it is called (#1907). The name of several
functions, none of which is chosen (`ambiguousName`), has no type
(`ambiguousCall`), and neither has a method of a value (`referenceError?`). -/
def funRefTy (prog : Program) (f : Name) : CheckM Ty := do
  if isLayout f then return .str ""
  if (foreignFunction? f).isSome then return .unknown
  if isAmbiguousName f then throw ((referenceError? f).getD (.ambiguousCall (markedBaseName f)))
  let some fd := findFun prog f | throw (.unknownVariable f)
  instCall prog f
  pure (funTy prog fd)

/-- Whether `e` is the name of several functions, none of which is chosen: as
an argument it has no error of its own, since its parameter's type may choose
one. -/
def unsettled : Expr → Bool
  | .funRef f => isAmbiguousName f
  | _ => false

/-- The type of the value `e` where a value of the type `t` is expected,
given `value`, its check: a function of the program named as a value
converts to `t` when its type converts to it (`nameConverts`), one of several
functions of a name, none of which is chosen, fits no `t`, the only method of its
name of a value has the error of its own (`referenceError?`), and any other
value has the type `value` gives. A C function is of the type of the call
of it. -/
def valueAt (prog : Program) (t : Ty) (e : Expr) (value : CheckM Ty) : CheckM Ty :=
  match e with
  | .funRef f => do
    if let some (.unsupportedBoundMethod m) := referenceError? f then throw (.unsupportedBoundMethod m)
    if isAmbiguousName f && !(t matches .unknown) then throw (.typeMismatch t .unknown)
    let u ← funRefTy prog f
    pure (if nameConverts u t || (foreignFunction? f).isSome then t else u)
  | _ => value

/-- `valueAt` for an argument of `callee` that a parameter of the type `t` takes: a
method of a value named without a call does not fit it. An element of a literal
(`literalCallee`) is no argument. -/
def argumentAt (prog : Program) (callee : Name) (t : Ty) (e : Expr) (value : CheckM Ty) : CheckM Ty :=
  match e with
  | .funRef f => match referenceError? f with
    | some err => throw (if callee == literalCallee then err else .typeMismatch t .unknown)
    | none => valueAt prog t e value
  | _ => valueAt prog t e value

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
