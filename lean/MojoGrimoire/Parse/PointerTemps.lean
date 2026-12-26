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
  prog.funs.any (holdsPointer ·.result) ||
    prog.structs.any fun sd => sd.methods.any (holdsPointer ·.result) || !(refOrigins prog sd.name).isEmpty

/-- The value that the place `p` is a part of when no variable holds it, and
the same part of any other place. A subscript whose getter gives a value is
one, and one whose getter gives a reference is a part of its receiver. What
a reference from a call names is none. -/
def TyEnv.madePart? (prog : Program) (env : TyEnv) (p : Place) : Option (Expr × (Place → Place)) :=
  let made (e : Expr) : Bool := !env.refResult prog (inferExpr prog env .unknown e).1
  match p with
  | .var _ => none
  | .deref x e => if x.startsWith "$ref" && made e then some (e, id) else none
  | .field q f => (env.madePart? prog q).map fun (e, part) => (e, fun h => .field (part h) f)
  | .transferred q => env.madePart? prog q
  | .index q i =>
    if getterSubscript prog env (.index q i) && made (.place (.index q i)) then some (.place (.index q i), id)
    else (env.madePart? prog q).map fun (e, part) => (e, fun h => .index (part h) i)

/-- Whether the place `p` is a part of a value that no variable holds. -/
def TyEnv.madePlace (prog : Program) (env : TyEnv) (p : Place) : Bool := (env.madePart? prog p).isSome

/-- The list, the array or the text that the view `e` shows when no variable holds it, and
the same view of what any other place holds, which it can only read: `Span(x)`,
a slice, and `x` itself where a view is expected. -/
def TyEnv.viewedValue? (prog : Program) (env : TyEnv) : Expr → Option (Expr × (Place → Expr))
  | .call "Span" [x] | .call "StringSpan" [x] | .call "StringSlice" [x] => (env.viewedValue? prog x).orElse fun _ => own x
  | .method (.deref x e) m es =>
    if (sliceOf m).isSome then
      ((env.viewedValue? prog e).orElse fun _ => own e).map fun (v, view) =>
        (v, fun h => .method (.deref x (view h)) m es)
    else own (.method (.deref x e) m es)
  | e => own e
where
  /-- The value `e`, when it is a list, an array or a text that a call or a literal
  makes. -/
  own (e : Expr) : Option (Expr × (Place → Expr)) :=
    match e, inferExpr prog env .unknown e with
    | .place _, _ | .transfer _, _ | .copy _, _ => none
    | _, (a, some (.list _)) | _, (a, some (.array ..)) =>
      if env.refResult prog a then none else some (e, fun h => readingView (.method h wholeSlice []))
    | _, (a, some .string) => if env.refResult prog a then none else some (e, fun h => (wholeTextOf (.place h)).1)
    | _, _ => none

/-- Whether the operand `e` is a part of what the getter of a subscript read late
gives, so that the value is made in the step in which the getters are called. -/
def TyEnv.madeLate (prog : Program) (env : TyEnv) : Expr → Bool
  | .place p => match env.madePart? prog p with
    | some (.place (.index q i), _) => lateBase prog env q (getterOf i)
    | _ => false
  | .call f (.place _ :: _) => lateGetter prog ((boundName? f).getD f)
  | _ => false

/-- What the iterator that the call `e` makes walks by a pointer, of what no
variable holds (#1825), as `TyEnv.pointedValues` says it: the receiver of `d.values()`,
and the iterables of a function that reads them. -/
def TyEnv.walkedValues (prog : Program) (env : TyEnv) (e : Expr) : Bool × List (Option Param) :=
  match e with
  | .method p m [] =>
    ((entriesMethods.lookup m).isSome && env.madePlace prog p && ((inferExpr prog env .unknown e).2.any isIteratorTy), [])
  | .call f es =>
    if !("iter" :: "reversed" :: iteratorFunctions ++ iterationFunctions).contains (givenNames f).2 then (false, []) else
    let t := (inferExpr prog env .unknown e).2
    if !t.any (fun t => isIteratorTy t && (originsIn t).any (·.2 matches .parts [⟨"$refPointer", _⟩])) then (false, []) else
    (false, es.map fun a =>
      let (a, t) := inferExpr prog env .unknown a
      let walked := t.any fun t => t matches .list _ | .array .. ||
        if isIteratorTy t then (givenNames f).2 == "zip" && copyingOf prog t != .implicit else (collectionElem? prog t).isSome
      if walked && !(a matches .place _ | .transfer _) && !t.any (env.inPlace prog a ·) then some ⟨.read, "iterable", .listIter .unknown .forward⟩ else none)
  | _ => (false, [])

/-- The call that gives the view that `e` shows (`heldShown`), and any other operand itself. -/
def unseen (e : Expr) : Expr :=
  match e with
  | .method (.deref _ c) m [] => if m == heldShown then c else e
  | _ => e

/-- Whether the call `e` cuts a text into a list of views, and the text is a part of a value that no variable
holds, as in `make().name.split()`: that value lives as long as the list does (#1820). `parts` of a path cuts its text. -/
def TyEnv.cutsValue (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .method p m _ =>
    let part := match p with
      | .field .. | .index .. => true
      | _ => false
    (m == "parts" || (m == "split" || m == "splitlines") && part) && env.madePlace prog p && match (inferExpr prog env .unknown e).2 with
      | some (.list (.listIter (.struct "$text") _)) => true
      | _ => false
  | _ => false

/-- What a pointer from the call `e` may point to, of what no variable holds:
whether the receiver is such a value, and for each argument the parameter
that it is passed for if it is one. -/
def TyEnv.pointedValues (prog : Program) (env : TyEnv) (e : Expr) : Bool × List (Option Param) :=
  let walked := env.walkedValues prog e
  if walked.1 || !walked.2.isEmpty then walked else
  if env.cutsValue prog e then (true, []) else
  if !givesPointers prog then (false, []) else
  let found (sig : Signature) (p : Option Place) (raw args : List Expr) : Bool × List (Option Param) :=
    let names := (originParts sig.result).map (·.root)
    let made := (sig.params.zip args).zip raw |>.map fun ((prm, a), e) =>
      let named := names.contains prm.name || isHeldView prm.ty && (originParts prm.ty).any (names.contains ·.root)
      let value := if isHeldView prm.ty then (env.viewedValue? prog e).isSome else match e with
        | .place p | .transfer p => env.madePlace prog p
        | _ => !env.refResult prog a
      if named && (prm.conv != .owned || isHeldView prm.ty) && prm.conv != .mutable && value then some prm
      else none
    let self := (sig.self.any fun s => names.contains s.name && s.conv != .owned && s.conv != .mutable) &&
      p.any (env.madePlace prog)
    if self || made.any Option.isSome then (self, made) else (false, [])
  match e, unseen (inferExpr prog env .unknown e).1 with
  | .call _ es, .call f args => ((callSig prog f).toOption.map (found · none es args)).getD (false, [])
  | .method p _ es, .call f args =>
    ((callSig prog f).toOption.map fun sig =>
      found { sig with self := sig.params.head?, params := sig.params.tail } (some p) es args.tail).getD (false, [])
  | .method _ _ es, .method p m args =>
    (((env.placeTy prog p).bind fun t => (methodSig prog t m args.length).toOption).map
      (found · (some p) es args)).getD (false, [])
  | _, _ => (false, [])

/-- Whether the method that `e` calls takes its receiver by `ref`. -/
def TyEnv.receivesRef (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match unseen (inferExpr prog env .unknown e).1 with
  | .call f _ => (callSig prog f).toOption.any fun sig => sig.params.head?.any (·.conv == .ref)
  | .method p m args => ((env.placeTy prog p).bind fun t => (methodSig prog t m args.length).toOption).any fun sig =>
    sig.self.any (·.conv == .ref)
  | _ => false

/-- Whether the pointer that `e` makes, or one from the call `e`, may point to a
value that no variable holds (`TyEnv.pointedValues`). -/
def TyEnv.pointsToValue (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  let (self, made) := env.pointedValues prog e
  self || !made.isEmpty || match e with
    | .method p "$pointer" _ => env.madePlace prog p
    | _ => false

/-- The pointer to the place `p`, a part of a value that a hidden variable
holds, which it can only read. -/
def keptPointer (p : Place) : Expr :=
  .list (.listIter .unknown (.pointer .reading .open)) [.method p pointerMaker []]

/-- The type of the hidden variable for the argument of the parameter
`prm`: that of the parameter, which the value converts to, unless it leaves
something to the argument. -/
def keptTy (prm : Param) : Ty := if prm.ty matches .listIter .. then .unknown else prm.ty

/-- The pointer or the view `e` from a call that passes `made` for its parameters, and for a `ref self` a value that no
variable holds when `self` tells so: it can only read when that value, or one passed for a `ref` parameter, is what it
may point to. So does a struct that holds such a pointer. An iterator stays as it is. -/
def TyEnv.readingValue (prog : Program) (env : TyEnv) (self : Bool) (made : List (Option Param)) (e : Expr) : Expr :=
  if !self && !made.any (·.any (·.conv == .ref)) then e else
  match (inferExpr prog env .unknown e).2 with
  | some (.struct s) =>
    if isIteratorTy (.struct s) || (Core.heldParts s).2.isEmpty then e else
    .list (.struct (heldName (heldStruct s) ((Core.heldParts s).2.map fun _ => (.reading, .open)))) [e]
  | some (.listIter _ (.view a)) => if a == .reading then e else readingView e
  | _ => .list (.listIter .unknown (.pointer .reading .open)) [e]

end MojoGrimoire.Parse
