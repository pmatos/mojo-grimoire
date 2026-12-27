import MojoGrimoire.Comptime.SizedTypes
import MojoGrimoire.Comptime.Turns
import MojoGrimoire.Comptime.Opened
import MojoGrimoire.Check.MemberKinds
import MojoGrimoire.Parse.AppliedMembers

/-!
A generic type of the library with its arguments, `Array[Int, n]` or
`List[Int].T`, in compile-time code. A size is computed there, and a type
before a member of it (#1224) is the type itself.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `k` is a method of the collection `t`, which may be called without a value
of the type, as in `Dict[K, V].fromkeys(xs, 1)`. -/
def collectionMethod (t : Ty) (k : Name) : Bool :=
  match t with
  | .fn _ g _ => ((appliedGeneric? g).bind Check.collectionMembers?).any (·.methods.contains k)
  | _ => false

/-- Whether the generic type `t` of the library has a member `k`, or its members are
not known here. -/
def mayHaveMember (t : Ty) (k : Name) : Bool :=
  let has (ms : Members) := triviallyFlags.contains k || (ms.kind? k).isSome
  match t with
  | .list _ => has listMembers
  | .array .. => has arrayMembers
  | .fn _ g _ => match appliedGeneric? g with
    | some "Optional" => has optionalMembers
    | some "Tuple" => has tupleMembers
    | some g => !collectionMethod t k && (Check.collectionMembers? g).all has
    | none => false
  | _ => false

/-- Whether `k` is a method, a field or the iterator type of the generic type `t` of the library. None
is computed at compile time: a method is a value of its own (`methodValueOf`), a field needs a
value of `t`, and the type of an iterator lacks its origin. -/
def uncomputedMember (t : Ty) (k : Name) : Bool :=
  let named (ms : Members) := ["IteratorType", "IteratorOwnedType"].contains k ||
    (ms.kind? k).any fun kind => kind.isMethod || kind == .field
  match t with
  | .list _ => named listMembers
  | .array .. => named arrayMembers
  | .fn _ g _ => (appliedGeneric? g).any fun g =>
    (if g == "Optional" then some Check.optionalMembers else if g == "Tuple" then some Check.tupleMembers else Check.collectionMembers? g).any named
  | _ => false

/-- Whether the member `k` of the generic type `h` of the library needs the arguments
of the type, so that the name `h` alone does not have it. -/
def needsArguments (h k : Name) : Bool :=
  (openLibrary.lookup h).any (·.any (·.1 == k)) || (h == "List" && mayHaveMember (.list .unknown) k)

/-- The text of the member `k` of the place `q`, where that is the name of a generic
type of the library with its arguments, or without them and the member is a type. -/
def appliedMember? (q : Place) (k : Name) : Option Name := do
  let .var g := q | none
  let (h, lists) := splitText g
  guard (memberedGenerics.contains h && (!lists.isEmpty || typeMemberNamed k))
  s!"{g}.{k}"

/-- The functions of `std.math` whose parameters follow from their arguments. -/
def unboundFunctions : List Name :=
  ["sqrt", "floor", "ceil", "trunc", "factorial", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan",
   "atan2", "sinh", "cosh", "tanh", "hypot", "fma", "copysign", "clamp", "align_up", "align_down", "cbrt", "erf",
   "exp2", "expm1", "log1p"]

/-- What the generic type `h` of the library with the arguments `args` is, whose
text is `x` with the suffixes `rest` after it, if it must be known here: a type with a size, a
vector, or one before a member. A function of `std.math` takes nothing in brackets. -/
def appliedLibrary (r : Reader) (sc : Scope) (x h : Name) (args : List BracketArg) (rest : List Suffix) :
    M (Option (Meaning × List Suffix)) := do
  if unboundFunctions.contains h && (← get).source.imported.contains h then reject sc (.arityMismatch h 0 args.length)
  if let some t ← sizedType? r sc h args then return some (.type t, rest)
  match h, args with
  | "SIMD", args | "Scalar", args =>
    if (VectorTy.ofName? x).isSome then pure none else
    pure (some (Meaning.type (← vectorApplied r sc h args), rest))
  | "Pointer", (_, t) :: os => do
    unless rest matches .member _ :: _ do return none
    let .type t ← r.meaning sc .unknown t | notType sc t
    -- Only an origin that no place gives stands here without a value (#1597).
    let kind : PointerKind ← match os, rest with
      | [], .member "T" :: _ | [(none, .place (.var "MutUntrackedOrigin"))], _ => pure .changing
      | [(none, .place (.var "ImmUntrackedOrigin"))], _ => pure .reading
      | _, _ => outside "a member of a pointer type with this origin"
    pure (some (.type (.listIter t (.pointer kind .untracked)), rest))
  | h, args => do
    unless memberedGenerics.contains h && (rest matches .member _ :: _) && args.all (·.1.isNone) do return none
    let ts ← args.mapM fun (_, e) => do
      match ← r.meaning sc .unknown e with
      | .type t => pure t
      | _ => notType sc e
    match h, ts with
    | "List", [t] => pure (some (.type (.list t), rest))
    | "List", _ => reject sc (.arityMismatch h 1 ts.length)
    | _, _ => pure (some (.type (appliedTy h ts), rest))

end MojoGrimoire.Comptime
