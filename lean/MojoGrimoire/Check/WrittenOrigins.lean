import MojoGrimoire.Check.OriginIndex

/-!
The errors of what a program writes in the place of an origin (#1822). Each argument for an origin parameter
is an origin, and each argument of `origin_of` a place. `MojoGrimoire.Check.OriginIndex` checks an index in one.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the subscript `x[i]` in an origin leads to in a value of type `t`. -/
inductive Subscripted where
  /-- The element of a list or a view, whichever the number is. -/
  | element (t : Ty)
  /-- The element of a tuple, which is a place of its own. -/
  | part (n : Int) (t : Ty)
  /-- What the reference names that the method `m` of a struct returns. -/
  | got (m : Name) (t : Ty)

/-- The type of what a subscript leads to. -/
def Subscripted.ty : Subscripted → Ty
  | .element t | .part _ t | .got _ t => t

/-- What the subscript `x[i]` in an origin leads to in a value of type `t`: a list takes any number, a tuple one that is
known before the program runs, and a struct what its method `__getitem__` takes, which has to return a reference. A
part of a text has no place. -/
def subscripted (prog : Program) (scope : IndexScope) (t : Ty) (i : IndexExpr) : Except CheckError Subscripted :=
  match t with
  | .struct _ => do
    let vs ← i.values prog scope
    if isTupleTy t then
      let n ← tupleNumber prog i vs
      return .part n (← fieldOf prog t (toString n))
    let m := (← getterForm prog t vs).name
    let sig ← methodSig prog t m 1
    if sig.origin.isNone then throw (.escapingReference "__getitem__")
    pure (.got m sig.result)
  | .num _ | .bool => throw (.escapingReference "__getitem__")
  | .string => do
    let vs ← i.values prog scope
    throw (if namesPart vs then .escapingReference "__getitem__" else textError vs)
  | _ => do
    let u ← match t with
      | .listIter u _ => pure u
      | .unknown => pure .unknown
      | _ => countedElem t
    if let some e := indexError prog scope i then throw e
    pure (.element u)

/-- What an index in the signature of `fd` knows of its parameters. One that is `mut` or taken by value may be changed, and
one that is `ref` may not, since the caller's variable may be one that nothing changes. -/
def paramScope (fd : FunDecl) : IndexScope := fun x =>
  (fd.params.find? (·.name == x)).map fun p => (p.ty, p.conv matches .mutable | .owned | .deinit)

/-- The error of the empty subscript `x[]` in an origin of a value of type `t`, which is not that of a pointer or of an
owner of a value. -/
def emptySubscript (prog : Program) (t : Ty) : Option CheckError :=
  match t with
  | .struct _ => if isTupleTy t then some (.arityMismatch "__getitem__" 1 0) else match getterForm prog t [] with
    | .error (.notAList _) | .ok _ => none
    | .error e => some e
  | .list _ | .array .. | .listIter _ (.view _) => some (.noMatchingMethod "__getitem__")
  | _ => none

/-- The error of a subscript in the steps `steps` of an origin that start at a value of type `t`, if that is known
(`subscripted`). -/
def subscriptError (prog : Program) (scope : IndexScope) : Option Ty → List OriginStep → Option CheckError
  | _, [] => none
  | t, s :: steps =>
    let index (i : IndexExpr) : Option CheckError := match t.map (subscripted prog scope · i) with
      | some (.error e) => some e
      | some (.ok r) => subscriptError prog scope (some r.ty) steps
      | none => (indexError prog scope i).or (subscriptError prog scope none steps)
    match s with
    | .index => index (.number "0")
    | .indexBy i => index i
    | .field f => subscriptError prog scope (t.bind fun t => (fieldOf prog t f).toOption) steps
    | .mut _ => subscriptError prog scope t steps
    | .element => subscriptError prog scope (t.bind fun t => (countedElem t).toOption) steps
    | .pointee => (t.bind (emptySubscript prog)).or (subscriptError prog scope none steps)
    | .origin => subscriptError prog scope none steps

/-- The error of the name `x`, which no variable in scope has, where an origin is expected: `V[x]`, or, where
`placed` holds, `origin_of(x)`. -/
def noOriginError (prog : Program) (placed : Bool) (x : Name) : CheckError :=
  if !namesNoPlace prog x then .unknownVariable x else if placed then .escapingReference x else .typeMismatch .unknown .unknown

end MojoGrimoire.Check
