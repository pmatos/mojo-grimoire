import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Check.PointerPlaces

/-!
Inference of pointers (#1822): what `Pointer(to=p)` and a type before its
arguments make, the operators and subscripts of a pointer, and the origins in
the types of what holds one.

`Pointer(to=p)` is a method of the place `p`, and a value that is no place is
held in a hidden variable, which the pointer names. `p[i]` is the place that
a method of the pointer `p` gives. A comparison of two pointers and a sum with
an offset are methods too. The type of each names the places that its
operands are, so it is found from the variables in scope
(`MojoGrimoire.Check.exprTyAt`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What inference knows of the places of the variables in scope: a variable
is its own place, unless it is a reference. -/
def TyEnv.located (env : TyEnv) : OriginEnv := fun x => do
  let t ← env.lookup x
  match env.origins.lookup x with
  | some (o, k) => some ⟨t, o, k⟩
  | none => some ⟨t, .parts [⟨x, []⟩], if env.fixed.contains x then .reading else .changing⟩

/-- The variables after the statement `s` binds a reference: its name stands
for the place that it is bound to. A name that may not change what it is
bound to is one that reads. -/
def TyEnv.locate (prog : Program) (env : TyEnv) : Stmt → TyEnv
  | .refDecl x e => match exprAt prog env.located e with
    | some l =>
      let kind := if env.fixed.contains x && !(l.kind matches .same _) then .reading else l.kind
      { env with origins := (x, l.origin, kind) :: env.origins }
    | none => env
  | _ => env

/-- The inferred value `r` of a variable, which `shownView` reads as a view: one that its type says is a view of any
origin stays one (#1822). -/
def TyEnv.anyView (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr × Option Ty :=
  match (seenBy? r.1).bind fun e => (exprTyAt prog env.located e).map (e, ·) with
  | some (e, t@(.listIter _ (.held _ .any))) => (e, some t)
  | _ => r

/-- The type `t` that a literal with the elements `es` is expected to have, where
it is that of a parameter with an origin parameter of the callee, or leaves an origin open (`leftToArgument`): the
elements say then what the origin is. -/
def TyEnv.elementOrigins (prog : Program) (env : TyEnv) (t : Ty) (es : List Expr) : Ty :=
  let plain := mapOrigins fun _ _ => (.inferred, .open)
  let filled (u v : Ty) : Ty :=
    if plain u != plain v then u else
    if (originParts u).any (isOpenRoot ·.root) then v else fromElements u v
  match t, elemTyAt prog env.located es with
  | .list u, some v => .list (filled u v)
  | .array u n, some v => .array (filled u v) n
  | _, _ => t

/-- The inferred `r`, with the origins that its type names found from what it
is made of. A type written before its arguments, `Pointer[T, o](to=p)`, and
one written with no origin, take it from the place. -/
def TyEnv.settle (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr × Option Ty :=
  if !r.2.any holdsPointer then r else
  let e := match r.1 with
    | .list t@(.list _) es | .list t@(.array ..) es => .list (env.elementOrigins prog (resolveOrigins prog env.located t) es) es
    | .list t [e] =>
      let t := resolveOrigins prog env.located t
      .list (if leavesOrigin t || t matches .listIter .unknown _ then ((exprTyAt prog env.located e).map (fillPointer t)).getD t else t) [e]
    | .list t es => .list (resolveOrigins prog env.located t) es
    | .listInit t es => .listInit (resolveOrigins prog env.located t) es
    | e => e
  (e, (exprTyAt prog env.located e).orElse fun _ => r.2)

/-- `MojoGrimoire.Parse.given`, and the origins in the type of the result. A view
whose type names its origin is read as a view (`shownView`), and one of a type
that names it is made where such a type is expected. -/
def TyEnv.givenAs (prog : Program) (env : TyEnv) (exp : Ty) (r : Expr × Option Ty) : Expr × Option Ty :=
  let r := match r.1 with
    | .method _ m _ => if makesHeld m then r else MojoGrimoire.Parse.given exp (shownView r)
    | _ => MojoGrimoire.Parse.given exp (shownView r)
  env.settle prog r

/-- The inferred `r` as what a tuple or an optional value holds: a view is one
whose type names its origin, and so is each view in a list or an array (#1820). -/
def TyEnv.heldElement (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.2 with
  | some (.listIter u (.view _)) => env.givenAs prog (.listIter u (.held .inferred .open)) r
  | some (.list (.listIter u (.view _))) => match r.1 with
    | .list _ es => env.settle prog (literal u es fun t => (.list t, .list t))
    | .listInit _ [.list _ es] =>
      let (made, t) := env.settle prog (literal u es fun t => (.list t, .list t))
      match t with | some (.list w) => (.listInit w [made], t) | _ => r
    -- `List(e)` of a list that a call makes: its elements are those that `e` gives.
    | .listInit v [e] =>
      if let some (.list (.listIter _ (.view _))) := exprTyAt prog env.located e then
        let (made, t) := env.givenAs prog (.list (.listIter u (.held .inferred .open))) (e, some (.list (.listIter u (.view .reading))))
        match t with | some (.list w) => (.listInit w [made], t) | _ => r
      else env.givenAs prog (.list (.listIter u (.held .inferred .open))) (.listInit v [e], r.2)
    | _ => env.givenAs prog (.list (.listIter u (.held .inferred .open))) r
  | some (.array (.listIter u (.view _)) n) => match r.1 with
    | .list _ es => env.settle prog (literal u es fun t => (.unknown, .array t n))
    | _ => r
  | _ => env.settle prog r
where
  /-- The literal of the views `es` of elements of type `u`, each as one whose type names its origin. `types`
  gives the type that the literal is written with and its own, from that of the elements. -/
  literal (u : Ty) (es : List Expr) (types : Ty → Ty × Ty) : Expr × Option Ty :=
    let es := es.map fun e => if (exprTyAt prog env.located e).any isView then heldView e else e
    let (written, t) := types ((elemTyAt prog env.located es).getD (.listIter u (.held .inferred .open)))
    (.list written es, some t)

/-- The elements `es` of a literal in braces, or the arguments of `Set`, with views whose types name what
they show: views that stand together all have the type that names what any of them shows. -/
def TyEnv.heldTogether (prog : Program) (env : TyEnv) (es : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  if !es.isEmpty && es.all fun r => r.2 matches some (.listIter _ (.view _)) then
    let t := (es.head?.bind (·.2)).getD textSpan
    match env.heldElement prog (.list .unknown (es.map (·.1)), some (.array t es.length)) with
    | (.list _ held, some (.array t _)) => held.map (·, some t)
    | _ => es
  else es.map (env.heldElement prog)

/-- The inferred element `r` of a literal: a list of views of texts is one whose type names the origin (#1820). -/
def TyEnv.heldTexts (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr × Option Ty :=
  if r.2 == some (.list textSpan) then env.heldElement prog r else r

/-- The pointer to what `e` gives: to the place that it is, or to a hidden
variable that holds the value. -/
def pointerMade (e : Expr) (reads := false) : Expr :=
  let p := match e with
    | .place p => p
    | e => .deref "$refPointer" e
  .method p pointerMaker (if reads then [.bool true] else [])

/-- The view that `args` make, `unsafe_ptr=p, length=n`: of the `n` values from
the target of the pointer `p` on (#1903). -/
def viewMade? (args : List Expr) : Option Expr :=
  match args.map splitKeyword with
  | [(some "unsafe_ptr", p), (some "length", n)] =>
    some (.method (match p with | .place p => p | e => .deref "$refPointer" e) spanMethod [n])
  | _ => none

/-- The call of the name `f` with `args` when it makes a pointer: `f` is a
pointer type of the library, or `Span`, which `hidden` tells that no declaration and no
variable hides, and the argument `to` gives the place. -/
def pointerCreation? (f : Name) (hidden : Bool) (args : List Expr) : Option Expr := do
  guard (!hidden)
  if f == "Span" then return ← viewMade? args
  if f == foreignTextName then return foreignTextMade args
  let kind ← pointerNames.lookup f
  let made : Expr := match args.map splitKeyword with
    | [(some "to", e)] => pointerMade e
    | es => .call (noMatchName f) (es.map (·.2))
  if kind == .inferred || made matches .call .. then return made
  return .list (.listIter .unknown (.pointer kind .open)) [made]

/-- The arguments `args` of the type `t` before them, `t(…)`: those of a
pointer type are the pointer that they make, of a place or of an address. An
address does not tell the origin, so `t` must. -/
def typedArguments (t : Ty) (args : List Expr) : List Expr :=
  let made := match args with
    | [.call f _] => f == fromAddress
    | [.method _ m []] => castMethods.contains m
    | _ => false
  if !namesPlaces t || made then args else
  match args.map splitKeyword with
  | [(some "to", e)] => [pointerMade e]
  | [(some "unsafe_from_address", e)] =>
    [.call (if leavesOrigin t then noMatchName "Pointer" else fromAddress) [e]]
  | es => [.call (noMatchName "Pointer") (es.map (·.2))]

/-- The place `p[i]` of the pointer `p` to a value of type `t`. -/
def offsetPlaceOf (p : Place) (i : Expr) : Place := .deref "$refOffset" (.method p offsetPlace [i])

/-- The operator `op` on the inferred operands `a` and `b`, when the first is
a pointer: a comparison with another, a sum with an offset, an integer of any type, or a
difference. -/
def TyEnv.pointerOperation (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr × Option Ty) :
    Option (Expr × Option Ty) := do
  let t ← a.2
  guard (namesPlaces t)
  guard (compares op || op == .add || op == .sub)
  let p := match a.1 with
    | .place p => p
    | e => .deref "$refPointer" e
  let m := binaryMethod op
  let e := Expr.method p m [if op == .add then intIndex .int b else b.1]
  let sig ← (methodSig prog t m 1).toOption
  -- Only a pointer is taken from a pointer. The checker rejects `e`, whatever is done with it.
  if op == .sub && !b.2.any namesPlaces then return (.list t [e], some t)
  return env.settle prog (e, some sig.result)

end MojoGrimoire.Parse
