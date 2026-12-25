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

/-- The value that the size `k` of an array or a vector stands for. -/
def State.sizeValue (st : State) (k : Nat) : Expr :=
  match st.sizes.find? (·.2 == k) with
  | some (key, _) => ((st.symbols.lookup (key ++ " : Int")).map (Expr.call · [])).getD (.int k)
  | none => .int k

/-- The normal form of twice the size that `k` stands for, if that has one: `k` stands
for the value of an expression, or for twice such a size, up to `fuel` times. -/
def State.doubledKey? (st : State) (k : Nat) (fuel : Nat := 8) : Option String :=
  (value fuel k).map fun e => (norm st.table false (.binary .mul (.int 2) e)).key
where
  /-- The value that `k` stands for. -/
  value : Nat → Nat → Option Expr
    | 0, _ => none
    | n + 1, k => match st.sizeValue k with
      | .int _ => if k ≥ 2 * unknownLength && k % 2 == 0 then (value n (k / 2)).map (.binary .mul (.int 2) ·) else none
      | e => some e

/-- The size that is the value of `e`, which is not known: a number that no
array and no vector of the program has, the same for equal values. The number of
twice an unknown size is twice its number. `what` says what it is the size of. -/
def sizeOf (e : Expr) (what : String := "the size of an array") : M Nat := do
  let st ← get
  unless st.checking do outside what
  let key := (norm st.table false e).key
  if let some k := st.sizes.lookup key then return k
  let k := match st.sizes.find? fun (_, k) => st.doubledKey? k == some key with
    | some (_, k) => 2 * k
    | none => unknownLength + st.sizes.length
  set { st with sizes := (key, k) :: st.sizes }
  pure k

/-- Notes the size that the method `m` gives of a vector with the unknown number `k` of
lanes: twice as many, for `join` and `interleave`. Half of them, for `split`, is
outside the subset. -/
def noteLanes (m : Name) (k : Nat) : M Unit := do
  let st ← get
  if m == "join" || m == "interleave" then
    if let some key := st.doubledKey? k then
      match st.sizes.lookup key with
      | none => set { st with sizes := (key, 2 * k) :: st.sizes }; return
      | some j => if j == 2 * k then return
  outside "a vector of twice or half an unknown number of lanes"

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
  | .call f [.str k] | .call f [.str k, .int _] => if f == expectedMember then some k else none
  | .call "$case" [.list .unknown [], .str k] => some k
  | _ => none

/-- Whether `e` names a member with no type before it, as `.int8`, or picks one of
two such. It is one of `DType` only where a `DType` is expected. -/
def isShortMember : Expr → Bool
  | .place _ => false
  | .call "$if" [_, a, b] => isShortMember a && isShortMember b
  | e => (dtypeName? e).isSome

/-- The members of `DType` that the model does not have: types of numbers, and
static methods. -/
def otherDTypes : List Name := ["invalid", "uint1", "uint2", "uint4", "float8_e3m4", "float6_e2m3fn", "float6_e3m2fn",
  "mantissa_width", "exponent_width", "max_exponent", "exponent_bias", "get_dtype", "_from_str"]

/-- Whether `k` is a method of `DType`, which its name alone does not call. -/
def isDTypeMethod (k : Name) : Bool :=
  !otherDTypes.contains k && (Check.dtypeMembers.kind? k).any (·.isMethod)

/-- The member `k` of `DType` as a value, when it has numbers. -/
def dtypeMember (sc : Scope) (k : Name) : M Expr := do
  if otherDTypes.contains k then outside s!"the member `DType.{k}`"
  if (NumTy.ofDType? k).isNone then reject sc (.unknownAttribute "DType" k)
  pure (dtypeValue k)

/-- The number type that the value `e` of `DType` names, if it is known: a
member, or the value of the running program that has the same number
(`MojoGrimoire.Parse.dtypeField`). -/
def knownDType? : Expr → Option NumTy
  | .place (.var x) => (x.dropPrefix? "DType.").bind fun k => NumTy.ofDType? k.toString
  | .call "DType" args => match args.getLast? with
    | some (.num x) => NumTy.all.find? (dtypeCodeValue · == x)
    | _ => none
  | _ => none

/-- The value `e` of `DType`, as the member that it is when that is known. -/
def namedDType (e : Expr) : Expr := (knownDType? e).elim e fun t => dtypeValue t.dtypeName

/-- The value that `e` has when it is a `DType`: a member that it names, a
constant or a parameter, or the arm of a conditional between two of these that
its test picks. While the test is not known, the value is not either. -/
def dtypeOf? (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  if let some k := dtypeName? e then return some (← dtypeMember sc k)
  match e with
  | .call "$if" [c, a, b] => do
    -- What the other arm is tells whose member a short one is.
    if isShortMember a && (← dtypeOf? r sc b).isNone then return none
    let some a ← dtypeOf? r sc a | pure none
    let some b ← dtypeOf? r sc b | pure none
    let .value c _ ← r.meaning sc .bool c | reject sc (.typeMismatch .bool .unknown)
    let st ← get
    let key (e : Expr) := (norm st.table false e).key
    if key a == key b then return some a
    match (norm st.table false c).truth? with
    | some c => pure (some (bif c then a else b))
    | none => if st.checking then some <$> symbolFor (norm st.table false (.call "$if" [c, a, b])) dtypeTy else pure none
  | .place p => do
    match ← r.known sc p with
    | some (.value e t) => pure (if t == dtypeTy then some e else none)
    | _ => pure none
  | _ => pure none

/-- The number type that the value `e` of `DType` names. One that is not known
stands for all of them. -/
def laneOf (e : Expr) : M NumTy := do
  if let some t := knownDType? e then return t
  let st ← get
  unless st.checking do outside "a vector of lanes of an unknown type"
  let key := (norm st.table false e).key
  let i := st.dtypes.findIdx (·.1 == key)
  if i == st.dtypes.length then set { st with dtypes := st.dtypes ++ [(key, e)] }
  pure (.int (.param i))

/-- The value of `DType` that names the number type `t`. -/
def State.dtypeOf (st : State) (t : NumTy) : Expr :=
  match t with
  | .int (.param i) => ((st.dtypes[i]?).map (·.2)).getD (dtypeValue "")
  | t => dtypeValue t.dtypeName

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
  if let some e ← dtypeOf? r sc e then return ← laneOf e
  match ← r.meaning sc .unknown e with
  | .value e t =>
    if t == dtypeTy then laneOf e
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
    | _ => reject sc (.arityMismatch x 2 1)
  | _ => reject sc (.arityMismatch x 1 0)

/-- The name `f` of an operation on vectors with the numbers in its brackets
written out: `slice[2]` for `slice[n]`. -/
def vectorCallee (r : Reader) (sc : Scope) (f : Name) : M Name := do
  let some (g, [.brackets args]) := nameParts f | pure f
  unless (vectorParameters ++ laneMoves).contains g do return f
  let args ← args.mapM fun (x, e) => do
    let isType := g == "cast" || (← dtypeOf? r { sc with static := true } e).isSome
    let text ← if let .bool b := e then pure (if b then "True" else "False") else if isType then do pure s!"DType.{← (·.dtypeName) <$> laneTypeIn r sc e}"
      else toString <$> numberIn r sc e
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
