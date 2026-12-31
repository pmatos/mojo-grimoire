import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.Conversion
import MojoGrimoire.Parse.DeadArms
import MojoGrimoire.Parse.Initializers
import MojoGrimoire.Parse.Implicit

/-!
The type of a conditional expression (#1753).

The two arms of `a if c else b` get one type. Arms of one type have that
type, and two equal literals their default type, so `1 if c else 1` is an
`Int`. When exactly one arm converts to the type of the other by
itself, that is the type: `1 if c else x` has the type of `x`. Otherwise,
where a type is expected and both arms convert to it, it is that one, as in
`var o: Optional[Int] = 1 if c else None` and in
`var x: Float64 = 1 if c else 2`. Two literals of one kind have their default
type otherwise. Any other two arms are
`typeMismatch`, also `1` and `2.5`, each of which converts to the type of
the other. A list literal in an arm takes the type expected of the
conditional. The result then converts as any value of its type does.

A type is expected by a `var` with a type, an assignment, a `return`, and
an element of a list or tuple literal that has one itself. Nothing is
expected by an argument, an operand or an arm of another conditional.

The name of a function has a type of its own, which tells the names and the default values of its
parameters and converts to a type `def(…) thin`, but no such type converts to it. So the name beside another value
gives the type of that value. The names of two functions give one type only when these agree, or
when one alone converts to the other, which may raise. The functions in a list literal merge from
the left in the same way.

Two pointers to one type of value give one that may point to what either does
(#1822).

An arm names storage when it is a variable, a parameter or `self`, or a
field of one of these at any depth. A `ref` binding, the variable of a
`for`, an element and the result of a call do not, nor does a `read`
parameter whose value is passed in registers. When both arms name storage
of one type, and at most one of them is a transfer, the conditional is a
reference to the arm that the condition chooses.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What decides the type that an arm of a conditional gives it: a literal
of a kind, with its value, a list literal of `n` elements, the first of the type `elem`, or
a value of a type. -/
inductive ArmTy where
  | integer (n : Int)
  | float (x : FloatNumber)
  | text (s : String)
  | sequence (n : Nat) (elem t : Ty)
  | value (t : Ty)
  deriving BEq

/-- The type that a value of the arm `a` has when nothing gives it
another. -/
def ArmTy.ty : ArmTy → Ty
  | .integer _ => .int
  | .float _ => float64
  | .text _ => .string
  | .sequence _ _ t | .value t => t

/-- What the arm `r`, inferred with its type, gives a conditional, if it has
a type. -/
def armTy? (r : Expr × Option Ty) : Option ArmTy :=
  match r.1, literalNumber? r.1, r.2 with
  | .int n, _, _ => some (.integer n)
  | _, some x, _ => some (.float x)
  | .str s, _, _ => some (.text s)
  | .list .unknown es, _, t => some (.sequence es.length
      (match t with | some (.array u _) => u | _ => .unknown) (t.getD .unknown))
  | e, _, t => ((materialized e t).filter (· != .unknown)).map .value

/-- Whether an arm of the kind `a` converts by itself to what an arm of the
kind `b` is. -/
def ArmTy.converts (prog : Program) (a b : ArmTy) : Bool :=
  a == b || (implicitInit? prog a.ty b.ty).isSome || isLength prog (some a.ty) && !(b matches .integer _) && lengthFits b.ty ||
      match a, b with
  | .integer _, .float _ | .float _, .integer _ => true
  | .integer _, .value t => t.isNum || (t.lanes?).isSome || heldTy? prog t == some a.ty
  | .float _, .value t => t.isNum || (t.lanes?).any (·.lane.isFloat) || heldTy? prog t == some a.ty
  | .sequence n u _, .value (.list v) => n == 0 || fits u v
  | .sequence n u _, .value (.array v m) => n == m && fits u v
  | .sequence .., .value t => t.isNum
  | .sequence .., .integer _ | .sequence .., .float _ => true
  | .text _, .value t => t == .string || t == staticText || heldTy? prog t == some .string
  | .value t, .value u =>
    MojoGrimoire.Check.converts t u || (t == staticText && u == .string) || (t == .bool && u == .num .bool) || (u.lanes?).any (t == .num ·.lane) ||
      (heldTy? prog u).any fun held => t == held || t == .noneType
  | _, _ => false
where
  /-- Whether an element of the type `u`, which may be a literal, fits one
  of the type `v`. -/
  fits (u v : Ty) : Bool := u == v || (u.isNum && v.isNum)

/-- Whether the arms `a` and `b` are literals of one kind. -/
def ArmTy.alike : ArmTy → ArmTy → Bool
  | .integer _, .integer _ | .float _, .float _ | .text _, .text _ => true
  | _, _ => false

/-- The type of a conditional whose arms are views of the types `t` and `u`, when one of them only
reads the elements that the other may change: so does the conditional (#1225). -/
def joinViews (t u : Ty) : Option Ty :=
  match t, u with
  | .listIter e (.view .reading), .listIter e' (.view .inferred)
  | .listIter e (.view .inferred), .listIter e' (.view .reading) =>
    if e == e' && !isTextSpan t && !isTextSpan u then some (.listIter e (.view .reading)) else none
  | _, _ => none

/-- Whether no list literal makes a value of the type `t`: a text, a `Bool` or a struct of the program. -/
def noList : Ty → Bool
  | .string | .bool => true
  | .struct s => !isLibraryName s && !s.startsWith "$"
  | _ => false

/-- The type of the conditional whose arms are `a` and `b` where the type
`exp` is expected, `unknown` when none is; `none` when they have no type in
common. -/
def mergedTy (prog : Program) (exp : Ty) (a b : ArmTy) : Option Ty :=
  if noList exp && (a matches .sequence .. || b matches .sequence ..) then none else
  if a == b then some a.ty else
  if let some t := joinPointers a.ty b.ty <|> joinViews a.ty b.ty then some t else
  match a.converts prog b, b.converts prog a with
  | true, false => some b.ty
  | false, true => some a.ty
  | _, _ =>
    if exp != .unknown && a.converts prog (.value exp) && b.converts prog (.value exp) then some exp
    else if a.alike b then some a.ty else none

/-- The function whose name the arm `e`, once inferred, is (`nameValue`). -/
def functionArm? (prog : Program) : Expr → Option FunDecl
  | .funRef f => findFun prog f
  | .call m [] => if m.startsWith (valueMaker "") then findFun prog (m.drop (valueMaker "").length).toString else none
  | _ => none

/-- The type of the conditional whose arms are the inferred `x` and `y`, where the type `exp` is
expected: that of `mergedTy`, unless an arm is the name of a function. -/
def armsTy (prog : Program) (exp : Ty) (x y : Expr × Option Ty) : Option Ty := do
  let fits (t u : Ty) := implicitlyFits t u || (implicitInit? prog t u).isSome
  match functionArm? prog x.1, functionArm? prog y.1, x.2, y.2 with
  | some f, some g, some t, some u =>
    if t == u && !clashingFunctions prog x y && f.params.map (·.name) == g.params.map (·.name) then some t
    else match t != u && fits t u, t != u && fits u t with
      | true, false => some u
      | false, true => some t
      | _, _ => if exp != .unknown && fits t exp && fits u exp then some exp else none
  | some _, none, some t, some u => if fits t u then some u else none
  | none, some _, some t, some u => if fits u t then some t else none
  | _, _, _, _ => mergedTy prog exp (← armTy? x) (← armTy? y)

/-- Whether the inferred value `r` is a function or the name of one. -/
def isFunction (prog : Program) (r : Expr × Option Ty) : Bool :=
  (r.2 matches some (.fn ..)) || (functionArm? prog r.1).isSome

/-- Whether the element `e` of a literal may be a function: a place, or a conditional. Only then is
the literal read as one of functions, so that the elements of others are inferred once. -/
def nameable : Expr → Bool
  | .place _ | .funRef _ => true
  | .call f _ => f == condCall
  | _ => false

/-- What two functions merge to, each a type and, for a function's name, the names of the parameters:
the type that both have, or the one that the other converts to, where a value counts as a name does. Of two
that convert to each other it is the one that is no name. The result is no name. -/
def mergedFunction (prog : Program) (a b : Ty × Option (List Name)) : Option (Ty × Option (List Name)) :=
  let fits (t u : Ty) := implicitlyFits t u || (implicitInit? prog t u).isSome
  if a.1 == b.1 then if a.2.isSome && b.2.isSome && a.2 != b.2 then none else some (a.1, none) else
  match fits a.1 b.1, fits b.1 a.1 with
  | true, true => if a.2.isSome == b.2.isSome then none else some (if a.2.isSome then b.1 else a.1, none)
  | true, false => some (b.1, none)
  | false, true => some (a.1, none)
  | false, false => none

/-- The literal of the inferred elements `es`, where no type is expected and all are functions. The
elements merge from the left (`mergedFunction`), and then each converts to the type that comes
out, a value only when the types differ in names. Where two have no type in common, or a value does not convert, the
last element of the literal is one that fits no function type. A literal of functions that take
any number of arguments is left to `mergedValues`. -/
def functionLiteral? (prog : Program) (es : List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  -- An instance of a generic function has no type in common with the name of another function.
  let names (e : Expr) : Option (List Name) := match e with
    | .funRef f => if isInstance prog f then some [f] else (functionArm? prog e).map (·.params.map (·.name))
    | e => (functionArm? prog e).map (·.params.map (·.name))
  let some ((t, name) :: rest) := es.mapM fun r => r.2.map (·, names r.1) | none
  guard (!rest.isEmpty && es.all (isFunction prog))
  let merged := rest.foldlM (mergedFunction prog) (t, name)
  let fits (u : Ty) := ((t, name) :: rest).all fun (t, name) => t == u || name.isSome || fnConverts t u
  match merged with
  | some (u@(.fn ..), _) =>
    -- With one type for all, the literal is one of these like any other.
    if name.isSome && rest.all (fun r => r.1 == u && r.2.isSome) && t == u then none
    else if fits u then some (.list (.array u es.length) (es.map (·.1)), some (.array u es.length)) else misfit t
  | some _ => none
  | none => misfit t
where
  /-- The literal with one more element, which is no function. -/
  misfit (t : Ty) : Option (Expr × Option Ty) :=
    let literal := Ty.array t (es.length + 1)
    some (.list literal (es.map (·.1) ++ [.bool true]), some literal)

/-- The literal of the elements `es` as one of functions (`functionLiteral?`), where neither the literal
nor its place gives a type `t` or `exp`. `infer` gives the elements for the types expected of them. -/
def functionList? (prog : Program) (t exp : Ty) (es : List Expr) (infer : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) :=
  if t == .unknown && exp == .unknown && es.all nameable then
    functionLiteral? prog (infer (List.replicate es.length .unknown))
  else none

/-- Whether the inferred value `r` is a name of several functions, none of which the type expected chooses. -/
def unchosen (r : Expr × Option Ty) : Bool := match r with
  | (.funRef f, none) => isAmbiguousName f
  | _ => false

/-- The one of the inferred `arms` of a conditional that names several functions, none of them chosen, unless another
arm is a value of another type, to which no function converts. -/
def unchosenArm? (arms : List (Expr × Option Ty)) : Option (Expr × Option Ty) :=
  if arms.any fun r => r.2.any fun t => !(t matches .fn ..) then none else arms.find? unchosen

/-- The declaration of the variable `h` that is the error of a conditional, of which the type `exp` is expected, whose
arms, inferred by `infer`, have no type in common: two names of types are no values at all, a name of
several functions says of none which it is, a list literal makes no value of the other arm's type, and braces that make no value of the type of the other arm
keep their own error. -/
def misfitArms (h : Name) (exp : Ty) (a b : Expr) (infer : Expr → Expr × Option Ty) : Stmt :=
  let (r, s) := (infer a, infer b)
  if let some u := unchosenArm? [r, s] then .decl h exp (some u.1) else
  if literalMisfits a b s.2 || literalMisfits b a r.2 then .discard (.call (noMatchName condCall) []) else
  match r, s with
  | (e, some t), (_, some u) =>
    if isTypeValueTy t && isTypeValueTy u then .decl h t (some e)
    else .decl h .noneType (some (if inBraces a != inBraces b then .call "$setOf" [] else .int 0))
  | _, _ => .decl h .noneType (some (.int 0))
where
  /-- Whether the arm `e` is a list literal that makes no value of the type expected or, where none is, of the
  type `t` of the other arm. -/
  literalMisfits (e other : Expr) (t : Option Ty) : Bool :=
    let given := if exp != .unknown then some exp else if other matches .list .unknown _ then none else t
    (e matches .list .unknown _) && given.any fun t => !(t matches .list _ | .array .. | .unknown)

/-- The type expected of the arm `a` of a conditional that `exp` is
expected of: that type for a list literal and for an arm that takes its type from its place
(`takesExpected`), and nothing otherwise. -/
def armExpected (exp : Ty) (a : Expr) : Ty :=
  if a matches .list .unknown _ || takesExpected a then exp else .unknown

/-- The type expected of the arm `a` beside the arm `b` (`armExpected`). Where nothing
is expected of the conditional, `.c` is a member of the type of `b`, which `infer` gives, and
braces make a value of that type. A
literal has a type of its own, without the members of the one that it gets by default, and that no
braces with names make. -/
def armBeside (exp : Ty) (a b : Expr) (infer : Expr → Expr × Option Ty) : Ty :=
  if exp != .unknown || !takesExpected a || takesExpected b then armExpected exp a else
  let r := armTy? (infer b)
  if lacksType a && !startsExpected a && r matches some (.integer _) | some (.float _) | some (.text _) then .unknown else
  match r with
  | some (.integer _) => .struct "IntLiteral"
  | some (.float _) => .struct "FloatLiteral"
  | some (.text _) => .struct "StringLiteral"
  | r => (r.map ArmTy.ty).getD .unknown

/-- The test for truth of the inferred condition `r` of an `if`, a loop or
a conditional, which calls `__bool__` on a struct that declares it. A type
without the method keeps the test, whose error comes once the operand has
its type (`unaryMisfit`, #195). -/
def truthTest (prog : Program) (r : Expr × Option Ty) : Expr :=
  if (lacks prog "__bool__" r.2).isSome then .unary .truth r.1 else toBool prog r.1 r.2

/-- Whether the place `p` names storage: a variable, a parameter or a field
of one. -/
def TyEnv.namesStorage (prog : Program) (env : TyEnv) : Place → Bool
  | .var x => (env.lookup x).any fun t =>
      !env.localRefs.contains x && !env.counters.contains x &&
        !(env.readParams.contains x && byValueIn prog t)
  | .field p _ => env.namesStorage prog p
  | _ => false

/-- The type of the storage that both arms `a` and `b` of a conditional
name, and whether one is a transfer, which leaves the reference to them
read-only; `none` when the conditional is a value. -/
def TyEnv.picked (prog : Program) (env : TyEnv) (a b : Expr) : Option (Bool × Ty) := do
  let arm : Expr → Option (Place × Bool)
    | .place p => some (p, false)
    | .transfer p => some (p, true)
    | _ => none
  let (p, x) ← arm a
  let (q, y) ← arm b
  guard (!(x && y) && env.namesStorage prog p && env.namesStorage prog q)
  let t ← env.placeTy prog p
  guard (t != .unknown && env.placeTy prog q == some t)
  pure (x || y, t)

/-- Whether `e` is the name of several functions, of which the type expected of a conditional chooses one where
`e` is an arm (#934). -/
def TyEnv.namesSeveral (prog : Program) (env : TyEnv) : Expr → Bool
  | .place (.var f) => (env.lookup f).isNone && (isAmbiguousName f || overloadedFun prog f)
  | _ => false

/-- The text of the type `t` in the name of the function that gives one of two places of it (`pickName`). The
text of a struct with an origin parameter does not say what its pointers may do, so its name stands there. -/
def pickedText (prog : Program) (t : Ty) : String :=
  match t with
  | .struct s => if s != heldStruct s && (appliedArguments prog (tupleName [Print.tyText t])).isNone then s else Print.tyText t
  | t => Print.tyText t

/-- The conditional whose condition and arms are `args`, where the type
`exp` is expected, with its type: the call that gives a reference to one of
two places (`pickName`), or the conditional with its parts inferred. `infer`
gives the parts where the types it takes are expected of them. An arm that names several functions, none
of the type expected, is the error of the whole. -/
def TyEnv.conditional (prog : Program) (env : TyEnv) (exp : Ty) (args : List Expr)
    (infer : List Ty → List (Expr × Option Ty)) : Expr × Option Ty :=
  match args with
  | [_, a, b] =>
    let arm (e : Expr) (beside : Ty) := if env.namesSeveral prog e then exp else beside
    let alone := Thunk.mk fun _ => infer [.unknown, .unknown, .unknown]
    let other (i : Nat) := fun (e : Expr) => alone.get.getD i (e, none)
    match infer [.unknown, arm a (armBeside exp a b (other 2)), arm b (armBeside exp b a (other 1))] with
    | [c, x, y] =>
      if let some r := unchosenArm? [x, y] then r else
      match env.picked prog a b with
      | some (fixed, t) =>
        (.call (pickName fixed (pickedText prog t)) [truthTest prog c, a, b], some t)
      | none =>
        (.call condCall [truthTest prog c, x.1, y.1],
          armsTy prog exp x y)
    | es => (.call condCall (es.map (·.1)), none)
  | _ => (.call condCall args, none)

end MojoGrimoire.Parse
