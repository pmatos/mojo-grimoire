import MojoGrimoire.Comptime.GivenTraits
import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Parse.DTypeSource
import MojoGrimoire.Parse.TypeConstants

/-!
What compile-time code asks of a type: whether it conforms to a trait,
whether it is another type, and whether a `DType` is another one. Where only
a declaration is checked, the answer for a parameter is a `Bool` that is not
known, always the same one for the same question
(`tests/sweep/comptime-if/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the type `t` names a parameter in the pass that checks every
declaration: a type that is one, or a number type. -/
def State.isOpenType (st : State) (t : Ty) : Bool :=
  (Ty.structNames t).any (isArchetype st.out) ||
    ((Print.tyText t).toLower.splitOn numberParamMark.toLower).length > 1

/-- The traits that the library's text for `is_trivially_copyable` and its like asks about
(`MojoGrimoire.Parse.triviallySource`), each with the trait that a type needs and its flag. -/
def triviallyTraits : List (Name × Name × Name) :=
  [("`triviallyCopyable", "Copyable", "__unsafe_is_trivially_copyable"),
   ("`triviallyMovable", "Movable", "__unsafe_is_trivially_movable"),
   ("`triviallyDeinitable", "Deinitable", "__unsafe_is_trivially_deinitable")]

/-- Whether the type `t`, which is no type parameter, has the trait `base` and is copied, moved or
destroyed without a call, which its flag `m` tells. -/
def conformsTrivially (t : Ty) (base m : Name) : M Expr := do
  let st ← get
  if !meetsBound st.out t base then return .bool false
  let some holds := triviallyFlag st.out m (st.out.structs.length + 20) t | outside "whether this type is trivial"
  pure (.bool holds)

/-- Whether the values of the type `t` are whole numbers, or vectors of these, for the machine: those that
`expect` takes (#2512). -/
def isWhole (t : Ty) : Bool :=
  t == .bool || t == dtypeTy || t.vector?.any (!·.lane matches .float _)

/-- `conforms_to(t, K)` for the traits `ks`, joined by `&`. For a type parameter
whose bounds do not give the trait it is not known. The question stands in the declaration `inside`. -/
def conforms (t : Ty) (ks : List Name) (inside : Name := "") : M Expr := do
  if ks == ["`triviallyForC"] then
    if t matches .fn .. then return .bool (t matches .fn _ _ .abiC)
  if ks == ["`triviallyWhole"] && !(← get).isOpenType t then return .bool (isWhole t)
  -- The type of one function has no declaration to name a trait.
  if isFunctionType t then return .bool false
  let parts ← (ks.flatMap namedTraits).mapM fun k => do
    if let some (base, m) := triviallyTraits.lookup k then
      if !(← get).isOpenType t then return [← conformsTrivially t base m]
    let some us := traitParts k 64 t | pure [Expr.bool false]
    us.mapM fun t => do
      tell t
      let st ← get
      let a := match t with
        | .struct a => a
        | _ => ""
      if let some (_, _, _, e) := st.conforms.find? fun (b, l, _) => a == b && k == l then return e
      let met ← st.conformsIn t k inside
      if !isArchetype st.out a || met then return .bool met
      let key := s!"conforms_to({a}, {k})"
      let e ← symbolFor (.other key) .bool
      modify fun st => { st with conforms := (a, k, .fact key, e) :: st.conforms }
      pure e
  match parts.flatten with
  | [] => pure (.bool true)
  | p :: ps => pure (ps.foldl (.binary .and) p)

/-- `t == u` for two types, or `t != u` when `equal` does not hold. For a type
parameter it is not known, unless both are the same. -/
def sameType (t u : Ty) (equal : Bool) : M Expr := do
  let st ← get
  let (a, b) := (settledNames (Print.tyText t), settledNames (Print.tyText u))
  if t == u || !(st.isOpenType t || st.isOpenType u) then return .bool ((t == u || a == b) == equal)
  let e ← symbolFor (.other (if a ≤ b then s!"{a} is {b}" else s!"{b} is {a}")) .bool
  pure (if equal then e else .unary .not e)

/-- `a == b` for two values of `DType`, or `a != b` when `equal` does not hold.
For a parameter it is not known, unless both are the same. One of them must
be more than `.int8`. -/
def sameDType? (r : Reader) (sc : Scope) (a b : Expr) (equal : Bool) : M (Option Expr) := do
  if isShortMember a && isShortMember b then return none
  let some x ← (if isShortMember a then pure (some (.bool true)) else dtypeOf? r sc a) | pure none
  let some y ← dtypeOf? r sc b | pure none
  let some x ← (if isShortMember a then dtypeOf? r sc a else pure (some x)) | pure none
  let st ← get
  -- The members of `DType` are in lower case.
  let text (e : Expr) : String := IntKind.foreign.foldr (fun k s => s.replace k.name.toLower k.settled.name.toLower) (norm st.table false e).key
  let (a, b) := (text x, text y)
  if a == b || ((knownMember? x).isSome && (knownMember? y).isSome) then return some (.bool ((a == b) == equal))
  let e ← symbolFor (.other (if a ≤ b then s!"{a} is {b}" else s!"{b} is {a}")) .bool
  pure (some (if equal then e else .unary .not e))

/-- The answer of the value of `DType` that `p` is to the question `m`: a
`Bool` that is not known for a parameter. -/
def askedDType? (r : Reader) (sc : Scope) (p : Place) (m : Name) : M (Option Expr) := do
  if (dtypeAnswer? "bool" m).isNone then return none
  let some e ← dtypeOf? r sc (.place p) | pure none
  match knownMember? e with
  | none => some <$> symbolFor (.other s!"{(norm (← get).table false e).key}.{m}()") .bool
  | some (k, _) => pure ((dtypeAnswer? k m).map .bool)

/-- The place `p` of the question `m` about a type, as `size_of` and `align_of` ask
it, for the type of numbers that a value of `DType` in its brackets names:
`size_of[dt]()`. A type that has no numbers takes one byte. No answer depends on an origin in the type,
whose variable may have moved. The name alone of a struct with origin parameters,
`size_of[V]()`, fits neither question (#2509). -/
def dtypeLayout (r : Reader) (sc : Scope) (p : Place) (m : Name) : M Place := do
  unless layoutMethods.any (·.2 == m) do return p
  let .deref x (.list (.listIter (.struct k) o) es) := p | pure p
  if k.startsWith "$#" then return p
  let named := match k.splitOn "." with
    | y :: ks => ks.foldl Place.field (.var y)
    | [] => .var k
  let some e ← dtypeOf? r sc (.place named)
    | match (r.ty sc (.struct k)).run (← get) with
      | .ok (t, st) => if omitsOrigin st.source t then reject sc (.noMatchingInit t) else if (originParts t).isEmpty then return p else
        set st
        return .deref x (.list (.listIter (mapOrigins (fun k _ => (k, .any)) t) o) es)
      | .error _ => return p
  let t ← match knownMember? e with
    -- One of fewer than eight bits takes a whole byte.
    | some (k, _) => pure (((NumTy.ofDType? k).filter (·.bits?.isSome)).getD (.int .int8))
    | none => laneOf e
  pure (.deref x (.list (.listIter (.num t) o) es))

/-- The member `k` that every type of numbers or of vectors has: the type of
its lanes as a `DType`, or their number. -/
def laneMember? (t : Ty) (k : Name) : M (Option Meaning) := do
  let some v := t.vector? | pure none
  match k with
  | "dtype" => pure (some (.value ((← get).dtypeOf v.lane) dtypeTy))
  | "length" => pure (some (.value ((← get).sizeValue v.length) lengthTy))
  | _ => pure none

/-- The error of the arguments `es` in the brackets of a question about the layout of a
type (`layoutQuestions`), if one of them is a value or names no member of `DType`. -/
def layoutMisfit? (es : List Expr) : Option CheckError :=
  if es.any (· matches .int _ | .num _ | .str _) then some (.noMatchingInit .unknown) else
  es.findSome? fun e => do
    let k ← dtypeName? e
    if e matches .call .. then return .unknownAttribute "AnyType" k
    guard ((dtypeCodes.lookup k).isNone && (dtypeMembers.kind? k).isNone)
    return .unknownAttribute "DType" k

end MojoGrimoire.Comptime
