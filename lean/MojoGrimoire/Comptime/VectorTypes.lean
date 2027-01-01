import MojoGrimoire.Comptime.Unread
import MojoGrimoire.Core.Length
import MojoGrimoire.Core.Vector

/-!
The types of vectors whose lanes compile-time code counts (#1813).

`SIMD[DType.uint8, W]` is a type once the value of `W` is known. Where only a
declaration is checked, the number of lanes is unknown: two types are the same
when their numbers of lanes have the same normal form, and no condition on the
number fails.

A parameter of the type `SIMDLength` is a number of lanes. An argument tells
what it is, which it never does for an `Int` in the same place. It converts to
an `Int`, and the arithmetic on one gives another
(`tests/sweep/simd/README.md`). In the running program it is a value of the
struct in `MojoGrimoire.Parse.LengthSource`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The size that is the value of `e`, which is not known: a number that no
array and no vector of the program has, the same for equal values. `what`
says what it is the size of. -/
def sizeOf (e : Expr) (what : String := "the size of an array") : M Nat := do
  let st ← get
  unless st.checking do
    readAll [.value e .unknown]
    outside what
  let key := (norm st.table false e).key
  if let some k := st.sizes.lookup key then return k
  let k := unknownLength + st.sizes.length
  set { st with sizes := (key, k) :: st.sizes }
  pure k

/-- The value that the size `k` of an array or a vector stands for. -/
def State.sizeValue (st : State) (k : Nat) : Expr :=
  match st.sizes.find? (·.2 == k) with
  | some (key, _) => ((st.symbols.lookup (key ++ " : Int")).map (Expr.call · [])).getD (.int k)
  | none => .int (writtenLength k)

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

/-- Whether `k` is a method of `DType`, which its name alone does not call. -/
def isDTypeMethod (k : Name) : Bool := (Check.dtypeMembers.kind? k).any (·.isMethod)

/-- The member `k` of `DType` as a value, when it names a type. -/
def dtypeMember (sc : Scope) (k : Name) : M Expr := do
  if (dtypeCodes.lookup k).isNone then
    if (Check.dtypeMembers.kind? k).isSome then outside s!"the member `DType.{k}`"
    reject sc (.unknownAttribute "DType" k)
  pure (dtypeValue k)

/-- The member of `DType` that the value `e` is, if it is known: one that it names, or
that whose number the value of the running program has
(`MojoGrimoire.Parse.dtypeField`). -/
def knownMember? : Expr → Option (Name × Nat)
  | .place (.var x) => (x.dropPrefix? "DType.").bind fun k => (memberCode? k.toString).map (k.toString, ·)
  | .call "DType" args => match args.getLast? with
    | some (.num x) => dtypeCodes.find? fun (_, n) => Number.ofInt (.int .uint8) n == x
    | _ => none
  | _ => none

/-- The number type that the value `e` of `DType` names, if it is known and the
model has numbers of it. -/
def knownDType? (e : Expr) : Option NumTy := (knownMember? e).bind (NumTy.ofDType? ·.1)

/-- The value `e` of `DType`, as the member that it is when that is known. -/
def namedDType (e : Expr) : Expr := (knownMember? e).elim e (dtypeValue ·.1)

/-- The `DType` of the lanes that the place `p` asks a type of numbers or of vectors
for, as `Int.dtype` does, where nothing of the program has the name of the type. -/
def numberDType? (sc : Scope) (p : Place) : M (Option Expr) := do
  let .field (.var x) "dtype" := p | pure none
  let some v := (NumTy.ofName? x).map (⟨·, 1⟩) <|> VectorTy.ofName? x | pure none
  if (sc.names.lookup x).isSome || (← sourceStruct? x).isSome then return none
  pure (some (dtypeValue v.lane.dtypeName))

/-- The value that `e` has when it is a `DType`: a member that it names, a
constant or a parameter, or the arm of a conditional between two of these that
its test picks. While the test is not known, the value is not either. -/
def dtypeOf? (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  if let .place p := e then if let some e ← numberDType? sc p then return some e
  -- What stands for an open parameter is a value as it is.
  if let .place (.var x) := e then if x.startsWith "DType.$" then return some e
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

/-- Rejects the call of the member `m` of the name `p` of `DType` when it is a constant,
which nothing calls. -/
def checkDTypeCall (r : Reader) (sc : Scope) (p : Place) (m : Name) : M Unit := do
  unless (dtypeCodes.lookup m).isSome do return
  let some (.type t) ← r.known sc p | return
  unless t == dtypeTy && (← sourceStruct? "DType").all isLibraryDType do return
  reject sc (.missingMethod t "__call__")

/-- The number type that the value `e` of `DType` names. One that is not known
stands for all of them. -/
def laneOf (e : Expr) : M NumTy := do
  if let some t := knownDType? e then return t
  if let some (k, _) := knownMember? e then outside s!"a number of the type `DType.{k}`"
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

/-- The callee of `SIMD[t](…)`, where `f` is `SIMD[t]`: the number of lanes is
that of the argument. As a type, `SIMD[t]` lacks one. -/
def anyLengthCallee? (r : Reader) (sc : Scope) (f : Name) : M (Option Name) := do
  let some ("SIMD", [.brackets [(x, t)]]) := nameParts f | pure none
  unless x.all (· == "dtype") && !isRest (x, t) && t != .place (.var "_") && (← get).source.structs.all (·.name != "SIMD") do return none
  pure (some (anyLengthPrefix ++ (← laneTypeIn r sc t).dtypeName))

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

/-- The methods that give vectors with twice as many lanes, or half as many. -/
def resizing : List Name := ["join", "interleave", "split", "deinterleave"]

/-- The name of the method `m` of `resizing` where a vector of the type `t`
calls it. When the number of lanes of that is unknown, the brackets hold the one of the
result. Twice an unknown number is what the program can write so. Half of one
is a number of its own, but for the `split` of a parameter that is a
`SIMDLength`, which is `W // 2`. -/
def resizedName (sc : Scope) (m : Name) (t : Option Ty) : M Name := do
  let some v := (t.bind Ty.lanes?).filter (·.isOpen) | pure m
  let st ← get
  let key (e : Expr) := norm st.table false e
  let e := st.sizeValue v.length
  let n := (key e).key
  let isLength := sc.names.any fun
    | (_, .value e t) => t == lengthTy && (key e).key == n
    | _ => false
  let made : Norm := if m == "join" || m == "interleave" then key (.binary .mul e (.int 2))
    else if m == "split" && isLength then key (.binary .floorDiv e (.int 2))
    else .other s!"SIMDLength({n}) {if m == "split" then "//" else "/"} 2"
  pure s!"{m}[lanes={← sizeOf (← symbolFor made .int)}]"

/-- The number of lanes `a op b`. A quotient of two known ones is computed, unlike
that of two `Int`s (`tests/sweep/vector-lengths/README.md`). -/
def lengthOperation (op : BinOp) (a b : Expr) : Expr :=
  match op, (plainNorm a).int?, (plainNorm b).int? with
  | .floorDiv, some m, some n => if n > 0 then .int (m.fdiv n) else .binary op a b
  | _, _, _ => .binary op a b

/-- What the expression `e` is as an `Int` when it is a number of lanes: a
parameter of that type, or arithmetic on one. -/
def lengthIn? (r : Reader) (sc : Scope) : Expr → M (Option Expr)
  | .place p => do
    if let some (.value e t) ← r.known sc p then
      if t == lengthTy then return some e
    pure none
  | .binary op a b => do
    unless lengthOperators.contains op && !compares op do return none
    let some a ← lengthIn? r sc a | pure none
    pure (some (lengthOperation op a ((← lengthIn? r sc b).getD (← r.expr sc b))))
  | .unary op a => do
    unless op matches .neg | .pos do return none
    pure ((← lengthIn? r sc a).map (.unary op))
  | _ => pure none

end MojoGrimoire.Comptime
