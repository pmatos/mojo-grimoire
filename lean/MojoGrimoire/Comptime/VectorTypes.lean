import MojoGrimoire.Comptime.Names
import MojoGrimoire.Core.Vector

/-!
The types of vectors whose lanes compile-time code counts (#1813).

`SIMD[DType.uint8, W]` is a type once the value of `W` is known. Where only a
declaration is checked, the number of lanes is unknown: two types are the same
when their numbers of lanes have the same normal form, and no condition on the
number fails.

A parameter of the type `SIMDLength` is a number of lanes. An argument tells
what it is, which it never does for an `Int` in the same place. It converts to
an `Int`, and the arithmetic on one gives another, which has no text
(`tests/sweep/simd/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type of the number of lanes of a vector. -/
def lengthTy : Ty := .struct "SIMDLength"

/-- The size that is the value of `e`, which is not known: a number that no
array and no vector of the program has, the same for equal values. `what`
says what it is the size of. -/
def sizeOf (e : Expr) (what : String := "the size of an array") : M Nat := do
  let st ← get
  unless st.checking do outside what
  let key := (norm st.table false e).key
  if let some k := st.sizes.lookup key then return k
  let k := unknownLength + st.sizes.length
  set { st with sizes := (key, k) :: st.sizes }
  pure k

/-- The type of the values that name the type of a scalar, `DType.int8`. Only
code of compile time has any. -/
def dtypeTy : Ty := .struct "DType"

/-- The member `k` of `DType` as a value. That of an unknown one has the name
of its parameter after `$`. -/
def dtypeValue (k : Name) : Expr := .place (.var ("DType." ++ k))

/-- Whether a parameter in brackets of the type `k` holds a value that only
code of compile time has: a number of lanes, or a `DType`. -/
def isStaticType (k : Name) : Bool := .struct k == lengthTy || .struct k == dtypeTy

/-- The member of `DType` that `e` names, as `DType.int8`, or as `.int8` where
one is expected. -/
def dtypeName? : Expr → Option Name
  | .place (.field (.var "DType") k) => some k
  | .call f [.str k] => if f == expectedMember then some k else none
  | _ => none

/-- The member `k` of `DType` as a value, when it has numbers. -/
def dtypeMember (k : Name) : M Expr := do
  if (NumTy.ofDType? k).isNone then outside s!"the type `DType.{k}`"
  pure (dtypeValue k)

/-- The value that `e` has when it is a `DType`: a member that it names, or a
constant or a parameter. -/
def dtypeOf? (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  if let some k := dtypeName? e then return some (← dtypeMember k)
  let .place p := e | pure none
  match ← r.known sc p with
  | some (.value e t) => pure (if t == dtypeTy then some e else none)
  | _ => pure none

/-- The number that the argument in brackets `e` is, an unknown one in the pass
that computes nothing. -/
def numberIn (r : Reader) (sc : Scope) (e : Expr) : M Int := do
  match ← r.meaning { sc with static := true } .unknown e with
  | .value e t =>
    unless t == .int || t == lengthTy || t == .unknown do reject sc (.typeMismatch .int t)
    match (plainNorm e).int? with
    | some k => pure k
    | none => Int.ofNat <$> sizeOf e "a number of lanes"
  | _ => reject sc (.typeMismatch .int .unknown)

/-- The type of the lanes that the argument in brackets `e` names. -/
def laneTypeIn (r : Reader) (sc : Scope) (e : Expr) : M NumTy := do
  let sc := { sc with static := true }
  let member : Expr → M NumTy
    | .place (.var x) => match NumTy.ofDType? (x.drop "DType.".length).toString with
      | some t => pure t
      | none => outside "a vector of lanes of an unknown type"
    | _ => outside "a value of `DType`"
  if let some e ← dtypeOf? r sc e then return ← member e
  match ← r.meaning sc .unknown e with
  | .value e t =>
    if t == dtypeTy then member e
    -- An expression with an error of its own, which is reported before.
    else if t == .unknown && (← get).checking then pure (.int .int)
    else reject sc (.typeMismatch dtypeTy t)
  | .type t => reject sc (.typeMismatch dtypeTy t)
  | _ => reject sc (.typeMismatch dtypeTy .unknown)

/-- The parameters of `SIMD`, or of `Scalar`, which has one lane. -/
def vectorParams (x : Name) : List CtParam :=
  { name := "dtype", bounds := [] } :: (if x == "SIMD" then [{ name := "length", bounds := [] }] else [])

/-- The type that `SIMD` or `Scalar`, the name `x`, is with the arguments
`args` in brackets. -/
def vectorApplied (r : Reader) (sc : Scope) (x : Name) (args : List BracketArg) : M Ty := do
  let given ← match assignArgs x (vectorParams x) args with
    | .ok given => pure (given.map (·.2))
    | .error e => reject sc e
  match given with
  | [t] :: rest => do
    let lane ← laneTypeIn r sc t
    match rest with
    | [] => pure (.num lane)
    | [[n]] => pure (VectorTy.ty ⟨lane, (← numberIn r sc n).toNat⟩)
    | _ => outside "a vector whose number of lanes is left out"
  | _ => outside "a vector whose type of lanes is left out"

/-- The name `f` of an operation on vectors with the numbers in its brackets
written out: `slice[2]` for `slice[n]`. -/
def vectorCallee (r : Reader) (sc : Scope) (f : Name) : M Name := do
  let some (g, [.brackets args]) := nameParts f | pure f
  unless vectorParameters.contains g do return f
  let args ← args.mapM fun (x, e) => do
    let text ← match ← dtypeOf? r { sc with static := true } e with
      | some _ => do pure s!"DType.{← (·.dtypeName) <$> laneTypeIn r sc e}"
      | none => toString <$> numberIn r sc e
    pure ((x.elim "" (· ++ "=")) ++ text)
  pure s!"{g}[{", ".intercalate args}]"

/-- The operators that give a number of lanes for one on their left. -/
def lengthOperators : List BinOp := [.add, .sub, .mul, .floorDiv, .mod, .pow, .bitAnd, .bitOr, .bitXor]

/-- What the expression `e` is as an `Int` when it is a number of lanes: a
parameter of that type, or arithmetic on one. -/
def lengthIn? (r : Reader) (sc : Scope) : Expr → M (Option Expr)
  | .place p => do
    if let some (.value e t) ← r.known sc p then
      if t == lengthTy then return some e
    pure none
  | .binary op a b => do
    unless lengthOperators.contains op do return none
    let some a ← lengthIn? r sc a | pure none
    pure (some (.binary op a ((← lengthIn? r sc b).getD (← r.expr sc b))))
  | .unary op a => do
    unless op matches .neg | .pos do return none
    pure ((← lengthIn? r sc a).map (.unary op))
  | _ => pure none

/-- The expression `e` where a number of lanes becomes an `Int`. -/
def asInt (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  match ← lengthIn? r sc e with
  | some e => pure e
  | none => r.expr sc e

/-- The functions of the prelude that a number of lanes may be an argument
of. -/
def takesLength (f : Name) : Bool := f == "range" || NumTy.all.any (·.name == f)

end MojoGrimoire.Comptime
