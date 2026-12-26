import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.Initializers
import MojoGrimoire.Parse.MemoryResults
import MojoGrimoire.Parse.OptionalValues

/-!
The conversions that a program declares (#1753).

An initializer declared `@implicit` takes one positional argument, and any
others have default values. Where a value of its struct is expected, a value
of the type of that argument becomes one: `var c: C = 1` is `var c: C = C(1)`.
The value is a variable's with a type, an assignment's, a `return`'s, an
argument, the other operand of an operator's method, or an element of a list
or a tuple that has a type. The type matches exactly, after a literal has
taken the type it has on its own, so `1` is an `Int`, and neither a `Float64`
nor a `Bool`: one conversion never follows another. A construction that is
written, as `S(1)`, converts its argument in the same way.

A `ref` parameter takes a converted value only when the value it is made from
is passed in registers and is no place (`TyEnv.inMemory`). A `mut` parameter takes none.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The expression that `infer` gives for each type expected, where the type
`exp` is: a type of optional values wraps it (`inferWrapped`), an
initializer may convert it (`converted?`), and a boolean scalar becomes a
`Bool` (#1813). A literal in `braces` is not wrapped. -/
def inferConverted (prog : Program) (exp : Ty) (infer : Ty → Expr × Option Ty) (braces := false) :
    Expr × Option Ty :=
  let r := inferWrapped prog exp infer braces
  -- A literal of a list calls an initializer that no variant has (#2059).
  if (variantTypes? prog exp).isSome && r.1 matches .list .unknown _ then (.call (noMatchName (typeName exp)) [], some exp) else
  -- A literal of a list calls an initializer that no `Error` has (#1918).
  let elements? := if exp == errorTy prog then (match r.1 with
    | .list .unknown es => some es
    | _ => none) else none
  if let some es := elements? then (.call (noMatchName "Error") es, some exp) else
  if exp == .bool && r.2 == some (.num .bool) then (.unary .truth (borrowedTransfer r.1), some .bool)
  else (converted? prog exp r).getD r

/-- The argument `r` that inference made of a literal in braces, where it makes no value of the type
`t` of the parameter: that is a mismatch of types (#1770). Where an initializer would convert the set
or the dictionary `alone` that the braces are by themselves, or takes what several values in the same braces
make where `infer` expects its parameter, it is the error of that initializer. An `Error` has initializers that take any value, and so has an optional value but for
a dictionary, which it must hold. -/
def misfitBraces (prog : Program) (t : Ty) (r : Expr × Option Ty) (infer : Ty → Expr × Option Ty) : Expr × Option Ty :=
  let alone := Thunk.mk fun _ => infer .unknown
  if t == errorTy prog then r else
  if let some u := heldTy? prog t then
    let open_ := match u with | .struct s => isArchetype prog s | _ => false
    if !open_ && alone.get.2.any (fun v => isDictTy v && v != u) then (.call chainMisfit [], none) else r
  else match r.1 with
  | .call f es =>
    let takes := es.length > 1 && f == setCall && (findStruct prog (typeName t)).any fun sd =>
      (initCandidates prog sd).zipIdx.any fun (c, i) => sd.implicitInits.contains i &&
        c.fd.params.head?.any fun p => p.ty.isNum && (infer p.ty).2 == some p.ty
    let none_ := es.isEmpty && f == noMatchName (methodCallee (typeName t) "__init__")
    if (none_ || [setCall, dictCall, noMatchName (typeName t)].contains f) && !takes && (converted? prog t alone.get).isNone then
      -- A type that is not declared yet has no traits here: naming it declares it for the next round.
      (.call chainMisfit ((alone.get.2.filter (undeclaredIn prog)).elim es fun u => [.list u []]), none)
    else r
  | _ => r

/-- The argument `a` that `infer` gives for each type expected, passed to the
parameter `prm`. One passed `mut` or `ref` is converted only from a value
passed in registers, or from a literal, and so no variable of a `StaticString` as a `String` (#1820), but a member or braces with no type before them take that of
the parameter (`takesExpected`), and never to a view (#1225). One that two initializers would convert
equally well is not converted (`ambiguousConversion?`), nor is a list literal that fits two (`literalInits`). -/
def TyEnv.inferPassed (prog : Program) (env : TyEnv) (prm : Param) (a : Expr) (infer : Ty → Expr × Option Ty) :
    Expr × Option Ty :=
  let exp := argumentTy prm a
  let exp := if a matches .list .. then leftToArgument exp else exp
  if (prm.conv == .mutable || prm.conv == .ref) && isHeldView exp && a matches .place _ then infer .unknown else
  if (prm.conv == .mutable || prm.conv == .ref) && isView exp && !(a matches .str _) then infer .unknown else
  let generic := match exp with | .struct s => isArchetype prog s | _ => false
  let tied (e : Expr) (t : Ty) := match e, t with
    | .call f es, .struct s => f == ambiguousName (methodCallee s "__init__") ||
      f == noMatchName (methodCallee s "__init__") && (es matches [.list .unknown _, .int _])
    | _, _ => false
  let converted (t : Ty) (r : Expr × Option Ty) := (converted? prog t r).filter (!tied ·.1 t)
  if exp == .unknown then
    let r := infer exp
    if (prm.conv == .mutable || prm.conv == .ref) && env.inMemory prog r then r else
    (((heldTy? prog prm.ty).bind (wrapped prm.ty · r)) <|> converted prm.ty r).getD r
  -- An `Error` is made of any argument that can be written, a literal of a list or a dictionary too,
  -- but in braces by its call, and for a reference only as elsewhere.
  else if (prm.conv == .mutable || prm.conv == .ref) && exp matches .struct _ &&
      !(isUntypedMember a || inBraces a && !generic || exp == errorTy prog && a matches .list .unknown _) then
    let r := infer .unknown
    if env.inMemory prog r || !r.2.any (fun t => byValueIn prog t || t matches .str _ | .noneType) then r
    else if let some u := heldTy? prog exp then (wrapped exp u r).getD r
    -- A literal of a text becomes a view of it.
    else (converted exp r).getD (if r.2 matches some (.str _) then infer exp else r)
  else if (prm.conv == .mutable || prm.conv == .ref) && exp == .string then
    let r := infer .unknown
    if r.2 == some staticText && env.inMemory prog r then r else infer exp
  else if exp == errorTy prog && prm.conv != .mutable && prm.conv != .ref &&
      !(isUntypedMember a || a matches .call "$setOf" _ | .call "$openBraces" _) then
    let r := infer .unknown
    -- The type of a dictionary may still wait for its declaration.
    (converted? prog exp r).getD (if r.2.isSome && !inBraces a then infer exp else r)
  else
    let r := infer exp
    if tied r.1 exp then infer .unknown else if inBraces a then misfitBraces prog exp r infer else r

/-- The inferred operand `r` passed to the parameter `prm` of a method that an
operator calls: an optional value that holds it, a conversion that the
parameter's type declares, or a literal that takes the parameter's type
(#2047). -/
def operandFor (prog : Program) (prm : Param) (r : Expr × Option Ty) : Expr × Option Ty :=
  (((heldTy? prog prm.ty).bind fun u => wrapped prm.ty u r) <|> converted? prog prm.ty r).getD
    (given prm.ty r)

/-- Whether a value of the type `u` fits the parameter `p`, also by a
conversion that its type declares. -/
def fitsParam (prog : Program) (u : Ty) (p : Param) : Bool :=
  implicitlyFits u p.ty || (implicitInit? prog u p.ty).isSome || isLength prog (some u) && lengthFits p.ty

/-- Whether the values `x` and `y` are two functions with no type in common: each
converts to the type of the other, which names its parameters in another way, or one
is an instance of a generic function and the other is not that one. -/
def clashingFunctions (prog : Program) (x y : Expr × Option Ty) : Bool :=
  match x, y with
  | (.funRef f, some t@(.fn ..)), (.funRef g, some u@(.fn ..)) =>
    let names (h : Name) := (findFun prog h).map (·.params.map (·.name))
    f != g && nameConverts t u && nameConverts u t && (isInstance prog f || isInstance prog g || names f != names g)
  | _, _ => false

/-- The elements of a literal that no type is expected of, where one that is
an optional value, or whose type has conversions, gives the others its type
(`mergedOptionals`, `converted?`). When the first two are functions with no type in
common (`clashingFunctions`), that is a mismatch of types, unless `expected` gives them
one. Two that have one give their literal a type to which any later function converts. -/
def mergedValues (prog : Program) (expected : Ty) (es : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  if expected == .unknown && es.all (·.2.isSome) && (match es with | x :: y :: _ => clashingFunctions prog x y | _ => false) then
    [(.call chainMisfit [], none)] else
  if let some es := lengthElements? prog es then es else
  let target := es.findSome? fun (_, t) => t.filter fun t =>
    es.any fun (_, u) => u.any fun u => (implicitInit? prog u t).isSome
  match target with
  | some t => es.map fun r => (converted? prog t r).getD r
  | none => mergedOptionals prog es

end MojoGrimoire.Parse
