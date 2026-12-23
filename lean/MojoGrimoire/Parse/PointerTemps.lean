import MojoGrimoire.Parse.ConversionOrder
import MojoGrimoire.Parse.PointerInfer

/-!
The values that a pointer from a call may point to (#1822).

The result of a call whose type names the origin of a parameter, such as
`Pointer[T, origin_of(b)]`, may point to the argument passed for it. When
that argument is a value that no variable holds, `T(1)` in `f(T(1))`, it lives
until the last use of the pointer, as a hidden variable declared before the
statement would. So it is made in one, and the arguments before it, which are
evaluated first, are made before it. Such a value can only be read through
the pointer.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a function or a method of the program gives a pointer. -/
def givesPointers (prog : Program) : Bool :=
  prog.funs.any (holdsPointer ·.result) || prog.structs.any (·.methods.any (holdsPointer ·.result))

/-- The value that the place `p` is a part of when no variable holds it, and
it is not what a reference names. -/
def TyEnv.madeValue? (prog : Program) (env : TyEnv) (p : Place) : Option Expr :=
  (madeRoot? p).filter fun e => !env.refResult prog (inferExpr prog env .unknown e).1

/-- Whether the place `p` is a part of a value that no variable holds. -/
def TyEnv.madePlace (prog : Program) (env : TyEnv) (p : Place) : Bool := (env.madeValue? prog p).isSome

/-- What a pointer from the call `e` may point to, of what no variable holds:
whether the receiver is such a value, and for each argument the parameter
that it is passed for if it is one. -/
def TyEnv.pointedValues (prog : Program) (env : TyEnv) (e : Expr) : Bool × List (Option Param) :=
  if !givesPointers prog then (false, []) else
  let found (sig : Signature) (p : Option Place) (raw args : List Expr) : Bool × List (Option Param) :=
    let names := (originParts sig.result).map (·.root)
    let made := (sig.params.zip args).zip raw |>.map fun ((prm, a), e) =>
      let value := match e with
        | .place p => env.madePlace prog p
        | _ => !env.refResult prog a
      if names.contains prm.name && prm.conv != .owned && value then some prm else none
    let self := (sig.self.any fun s => names.contains s.name && s.conv != .owned) &&
      p.any (env.madePlace prog)
    if self || made.any Option.isSome then (self, made) else (false, [])
  match e, (inferExpr prog env .unknown e).1 with
  | .call _ es, .call f args => ((callSig prog f).toOption.map (found · none es args)).getD (false, [])
  | .method _ _ es, .method p m args =>
    (((env.placeTy prog p).bind fun t => (methodSig prog t m args.length).toOption).map
      (found · (some p) es args)).getD (false, [])
  | _, _ => (false, [])

/-- Whether the pointer that `e` makes, or one from the call `e`, may point to a
value that no variable holds (`TyEnv.pointedValues`). -/
def TyEnv.pointsToValue (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  let (self, made) := env.pointedValues prog e
  self || !made.isEmpty || match e with
    | .method p "$pointer" _ => env.madePlace prog p
    | _ => false

/-- The place `p` once a hidden variable holds its value, which stays in it. -/
def keptPlace : Place → Place
  | .transferred p => keptPlace p
  | .field p f => .field (keptPlace p) f
  | .index p i => .index (keptPlace p) i
  | p => p

/-- The pointer to the part `p` of a value that the hidden variable `h` holds,
which it can only read. -/
def keptPointer (h : Name) (p : Place) : Expr :=
  .list (.listIter .unknown (.pointer .reading .open)) [.method (rebase (.var h) p) pointerMaker []]

/-- The type of the hidden variable for the argument of the parameter
`prm`: that of the parameter, which the value converts to, unless it leaves
something to the argument. -/
def keptTy (prm : Param) : Ty := if prm.ty matches .listIter .. then .unknown else prm.ty

/-- The pointer `e` from a call that passes `made` for its parameters: it can
only read when a `ref` parameter names a value that no variable holds. -/
def readingValue (made : List (Option Param)) (e : Expr) : Expr :=
  if made.any (·.any (·.conv == .ref)) then .list (.listIter .unknown (.pointer .reading .open)) [e] else e

end MojoGrimoire.Parse
