import MojoGrimoire.Parse.Unsettled
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.String
import MojoGrimoire.Print.Type

/-!
The type of a tuple literal and of an element of a tuple (#1332).

`(e₁, …, eₙ)` where a type of tuples of `n` elements is expected gives each
element the type of its place in it, as a declaration of a variable of
that type does. Everywhere else, and where an element does not fit its
place, each element keeps the type it has on its own, a string literal's
being `String`, and the types of the elements make the tuple's. `t[K]`
with an index `K` known when the program is compiled is the field `K` of
the tuple. Any other index stays a subscript, which a tuple does not have.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether an element inferred with the type `t` fits its place of type
`u` in a tuple; one with no type has an error of its own. -/
def fitsElement (u : Ty) (t : Option Ty) : Bool :=
  t.all fun t => t == u || Check.converts t u || (u == .string && textTy (some t))

/-- The value `e` of `q[i] = e`, which the compiler reads before it calls
the getters of the subscripts read late in `i` (#191): such a subscript is
a call of its getter as a method, made as `e` is evaluated. -/
def eagerValue (prog : Program) : Expr → Expr
  | .call g (.place r :: args) =>
    if lateGetter prog g then .method r (((calleeMethod g).map (·.2.1)).getD "__getitem__") args else .call g (.place r :: args)
  | e => e

/-- Whether an element of a tuple literal names a type of the program or the
prelude, which is no value: no element is left in its place, and the
literal fits no initializer of a tuple. -/
def typeElement (prog : Program) : Expr × Option Ty → Bool
  | (.place (.var x), none) => nameKind prog x == .type
  | _ => false

/-- What stays of the values `es` in a call that no function fits since one of them cannot move: that one
is not moved, so its own transfer is no error (#2051). -/
def unmoved (prog : Program) (es : List (Expr × Option Ty)) : List Expr :=
  (es.filter fun (e, t) => !(e matches .transfer _ && t.any (lacksBound prog · "Movable"))).map (·.1)

/-- The tuple literal of `n` elements where the type `exp` is expected:
`elements ts` gives the elements, with their types, inferred where the
types `ts` are expected of them. It is the construction of its type, or
stays a literal when an element has no type. An element expected to have
a type, which the name of a type does not fit, is read as it is converted, so a subscript read late is read in its
turn there (`eagerValue`). -/
def tupleLiteral (prog : Program) (exp : Ty) (n : Nat)
    (elements : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  let elements := fun ts => (elements ts).filter (!typeElement prog ·)
  let placed := (tupleTypes? prog exp).bind fun us =>
    if us.length != n then none else
    let es := elements us
    if es.length == n && (us.zip es).any fun (u, _, t) => t.any isTypeValueTy && !isTypeValueTy u then some (.call chainMisfit [], none) else
    -- An element moves into the tuple.
    if es.length == n && us.any (lacksBound prog · "Movable") then some (.call (noMatchName tupleCall) (unmoved prog es), none) else
    if es.length == n && (us.zip es).all fun (u, _, t) => fitsElement u t then some (construction exp (es.map (eagerValue prog ·.1)), some exp)
    else none
  match placed with
  | some r => r
  | none =>
    let es := elements []
    if es.length != n then (.call tupleCall (es.map Prod.fst), none) else
    match es.mapM fun (e, t) => (materialized e t).filter (· != Ty.unknown) with
    | some ts =>
      if ts.any (lacksBound prog · "Movable") then (.call (noMatchName tupleCall) (unmoved prog es), none) else
      let t := tupleOf ts
      (Expr.call (typeName t) (es.map Prod.fst), some t)
    | none => if es.any fun (e, _) => unsettled e || startsExpected e || isUntypedBraces e then
        (.call (noMatchName tupleCall) ((es.filter fun (e, _) => !unsettled e && !startsExpected e).flatMap fun (e, _) =>
          match e with
          | .call _ held => if isUntypedBraces e then held else [e]
          | _ => [e]), none)
      else (Expr.call tupleCall (es.map Prod.fst), none)

/-- The value of the type `t` that `Tuple[…]()` gives a place of that type:
zero, `False`, an empty string or list, or what the struct's initializer
of no arguments makes. -/
def defaultElement (prog : Program) : Ty → Option Expr
  | .int => some (.int 0)
  | .num t => some (.num (.ofInt t 0))
  | .bool => some (.bool false)
  | .string => some (.str "")
  | .noneType => some (.call noneCall [])
  | t@(.list u) => some (.listInit u []) |>.filter fun _ => conformsTo prog t "Defaultable"
  | t@(.struct s) => if conformsTo prog t "Defaultable" then some (.call s []) else none
  | _ => none

/-- The construction `Tuple[…](e₁, …, eₙ)` of the type `t`, whose elements
have the types `us`, from the inferred arguments `es`. -/
def tupleCreation (prog : Program) (t : Ty) (us : List Ty) (es : List (Expr × Option Ty)) :
    Expr × Option Ty :=
  let made (s : Ty) := holdsPointer t && s matches .struct _ && typeName s == typeName t
  match es with
  | [(e, some s)] => if made s then (.list t [e], some t) else (construction t [e], some t)
  | [] => (construction t ((us.mapM (defaultElement prog)).getD []), some t)
  | es => (construction t (es.map Prod.fst), some t)

/-- The value that braces around `n` elements make where a tuple or an array `t` is expected: the tuple of
as many elements as it has, and with none of them the default of each element, for an array too
(#1770). -/
def bracedElements? (prog : Program) (t : Ty) (n : Nat) (elements : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) :=
  match t with
  | .array u k => do
    guard (n == 0)
    return (.list t (List.replicate k (← defaultElement prog u)), some t)
  | _ => do
    let us ← tupleTypes? prog t
    guard (n == us.length || n == 0 && us.all fun u => (defaultElement prog u).isSome)
    return tupleCreation prog t us (elements us)

/-- The calls of the prelude that tuples have: `len(x)` is the method
`__len__` of a tuple, and of a value of a struct that conforms to `Sized`
or `SizedRaising`, and `Tuple(e₁, …, eₙ)` makes a tuple of the types that the
arguments have on their own. `args` holds the inferred arguments. -/
def tupleConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) :=
  if !builtinName prog f then none
  else if f == "len" then
    match args.get with
    | [(e, some t)] =>
      let sized := conformsTo prog t "Sized" || conformsTo prog t "SizedRaising"
      let method := (declaredMethod prog (some t) "__len__").map (·.2)
      -- The struct is rejected for such a method, after the bodies, which see only the trait.
      if sized && method.any (·.params.countP (·.conv != .out) != 1) then some (.int 0, some .int) else
      if (isAppliedTy t || sized) && method.isSome
      then some (.call (methodCallee (typeName t) "__len__") [borrowedTransfer e], some .int) else none
    | _ => none
  else if f == "Tuple" then some (tupleLiteral prog .unknown args.get.length fun _ => args.get)
  else none

/-- The type expected of the argument `a` passed to the parameter `prm`: a
tuple literal is made before it is passed, so nothing is expected of it, nor
of a conditional (#1753). The list that a conditional chooses becomes a view
of it where one is taken (#1225), but its literals are no views. -/
def argumentTy (prm : Param) (a : Expr) : Ty :=
  match a with
  | .call "$tuple" _ => .unknown
  | .call "$if" arms => if isView prm.ty && !arms.any (· matches .list ..) then prm.ty else .unknown
  | _ => prm.ty

/-- The integer that the index `e` of a tuple is when the program is compiled: one that is written out, the
length of a literal of a text, or a sum of such. -/
def constIndex : Expr → Option Int
  | .method (.deref _ (.str s)) "byte_length" [] => some s.utf8ByteSize
  | .binary op a b => do pure ((← op.arith) (← constIndex a) (← constIndex b))
  | e => constInt e

/-- `p[i]` where `p` has the type `t`, if that is a type of tuples and the
index, as `infer` gives it, is an integer known when the program is
compiled: the field of that name. -/
def tupleElement (prog : Program) (p : Place) (t : Option Ty) (infer : Ty → Expr) :
    Option (Place × Option Ty) := do
  let t ← t
  guard (isTupleTy t)
  let k ← constIndex (infer .int)
  let f := toString k
  pure (.field p f, (fieldOf prog t f).toOption)

end MojoGrimoire.Parse
