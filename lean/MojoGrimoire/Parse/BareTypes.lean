import MojoGrimoire.Parse.InferExpr

/-!
A variable whose type is written without its parameters (#1819):
`var xs: List = [1, 2]`.

The initial value gives them, once and for good, so the variable is declared
as one with the whole type written. A literal gives a list the type that its
first element has alone, and the others are converted to it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name that `s` is with nothing in brackets but `_` or `...`, which leave
the parameters open as the name alone does. -/
def openedName (s : Name) : Name :=
  ((s.dropSuffix? "[_]" <|> s.dropSuffix? "[...]").map (·.toString)).getD s

/-- Whether a variable of the type `t` with a value has its parameters in
brackets from that (`bareDecl`), in the program `prog`. -/
def isBareType (prog : Program) : Ty → Bool
  | .struct s => (["List", "Array", "SIMD", "Scalar", "Span", "Tuple", "Variant"].contains (openedName s) || s == "Atomic" && prog.imported.contains s) &&
      (findStruct prog (openedName s)).isNone ||
      s == templateTrait && prog.imported.contains s
  | _ => false

/-- Whether `u` is a type that `s`, written alone, can stand for. -/
def standsFor (s : Name) (u : Ty) : Bool :=
  match s, u with
  | "List", .list _ | "Array", .array .. | "Scalar", .num _ => true
  | "SIMD", u => u.vector?.isSome
  | "Span", u => isView u
  | "Atomic", .struct u => genericOf? u == some s
  | "Variant", .struct u => isVariantName u
  | "TString", u => isTemplateTy u
  | _, _ => false

/-- Whether the element `e` of a list literal, `u` its type on its own, goes with a first
element of the type `t`: it has this type, or is converted to it. `infer` gives an
expression that type. -/
def joinsFirst (prog : Program) (infer : Expr → Expr × Option Ty) (t : Ty) (e : Expr) : Bool :=
  let r := infer e
  let number := match e with
    | .int _ | .num _ | .unary .neg _ => t.isNum
    | .list .unknown _ => !basic t
    | _ => false
  number || (materialized r.1 r.2).all fun u => u == t || Check.converts u t || !(basic t || basic u || u == .noneType) ||
    (converted? prog t r).isSome || (heldTy? prog t).isSome
where
  /-- Whether `t` is the type of a number, a truth value or a text. -/
  basic (t : Ty) : Bool := t matches .num _ | .bool | .string

/-- The type and the initial value of a variable declared with the type `t`
and the initial value `init`, where `t` has its parameters from `init` when it
is written without them. `infer` gives an expression its type on its own. A
value of another type fits no such type. No initializer takes a literal that says
nothing of the parameters or whose elements have no type in common. A view and a
tuple are what `Span(e)` and `e` alone are. -/
def bareDecl (prog : Program) (infer : Expr → Expr × Option Ty) (t : Ty) (init : Option Expr) :
    Ty × Option Expr :=
  match t, init with
  | .struct s, some e =>
    if !isBareType prog t then (t, init) else
    let s := openedName s
    let own (e : Expr) := let r := infer e; materialized r.1 r.2
    let none_ (es : List Expr) := (.unknown, some (.call (noMatchName s) es))
    match s, e with
    | "List", .list .unknown (first :: rest) | "Array", .list .unknown (first :: rest) =>
      match own first with
      | some t => if !rest.all (joinsFirst prog infer t) then none_ (first :: rest) else (if s == "List" then .list t else (own e).getD .unknown, init)
      | none => (.unknown, init)
    | _, .list .unknown es => none_ es
    | _, _ => match own e with
      | none => (.unknown, init)
      | some u =>
        if s == "Tuple" && isTupleTy u then (t, init) else
        if s == "Span" && u matches .list _ | .array .. then (.unknown, some (.call "Span" [e])) else
        -- One value gives a variant no types to choose from (#2059).
        if s == "Variant" && !standsFor s u then (.unknown, some (otherType u)) else
        (if standsFor s u then u else .list .noneType, init)
  | _, _ => (t, init)

/-- The type that a comprehension with the method `m`
(`MojoGrimoire.Core.compMethod`) has where the type `t` is expected, and the statements after it:
when `t` is written without its parameters, the elements come too late to give them, an error. -/
def bareComprehension (prog : Program) (t : Ty) (m : Name) : Ty × List Stmt :=
  if !isBareType prog t then (t, []) else
  let fits := m == "append" && match t with
    | .struct s => openedName s == "List"
    | _ => false
  (.unknown, [.decl "_" (indexErrorType (if fits then .typeMismatch t .unknown else .missingMethod .unknown m)) none])

/-- The type written in `ref x: T = e`, if there is one, and `e`
(`typedRefCall`). -/
def typedRef : Expr → Option Ty × Expr
  | .call "$typed" [.list t _, e] => (some t, e)
  | e => (none, e)

/-- Whether the type `t`, written without its parameters, can stand for `u`. -/
def standsAlone (prog : Program) (t u : Ty) : Bool :=
  match t with
  | .struct s => (findStruct prog s).isNone && standsFor (openedName s) u
  | _ => false

/-- The type written for the reference to the value `e`, with the value of that type that `e`
converts to: a new one, which the reference then holds as a variable does. One that lives in
a register has no storage to refer to. `infer` infers for an expected type. -/
def convertedRef (prog : Program) (infer : Ty → Expr → Expr × Option Ty) (written : Option Ty) (e : Expr) :
    Option (Ty × Expr) := do
  let t ← written
  guard (t != .unknown && (isOptionalTy t || !registerValue prog t))
  let (plain, u) := infer .unknown e
  guard (materialized plain u != some t)
  let (made, v) := infer t e
  guard (v == some t && !(made matches .place _ | .transfer _))
  pure (t, made)

/-- The type written for the reference to the value `e`, with that value, when
its own type is another one that does not convert to it (`convertedRef`). A literal of a type that
lives in a register has no storage to refer to, whatever its own type. -/
def misfitRef (prog : Program) (infer : Expr → Expr × Option Ty) (written : Option Ty) (e : Expr) :
    Option (Ty × Expr) := do
  let t ← written
  let (e, u) := infer e
  guard (!constantArg e || !registerValue prog t)
  let u ← materialized e u
  guard (t != u && !standsAlone prog t u)
  pure (t, borrowedTransfer e)

end MojoGrimoire.Parse
