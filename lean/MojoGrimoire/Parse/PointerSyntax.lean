import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Parse.Monad
import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Check.PointerTypes

/-!
The parsing of pointer types (#1822): `Pointer[T, o]`, `MutPointer[T, o]` and
`ImmPointer[T, o]`, with `mut=True,` or `mut=False,` before `T`.

The origin `o` is `_`, which leaves it to the value, `origin_of(p, …)` of
places, the origin of a pointer, `p.origin`, an origin parameter of the
function, or one of the names that the library gives to the origin of memory
that no variable holds. A type written with an origin keeps the path as
written: only the types of the variables tell what it names
(`MojoGrimoire.Parse.resolveOrigins`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The origins of memory that no variable holds, by the library's names. -/
def namedOrigin? : Name → Option (PointerKind × PointerOrigin)
  | "MutUntrackedOrigin" | "MutUnsafeUntrackedOrigin" => some (.changing, .untracked)
  | "ImmUntrackedOrigin" | "ImmUnsafeUntrackedOrigin" => some (.reading, .untracked)
  | "MutUnsafeAnyOrigin" | "MutAnyOrigin" => some (.changing, .any)
  | "ImmUnsafeAnyOrigin" | "ImmAnyOrigin" | "ImmutAnyOrigin" => some (.reading, .any)
  | "ImmStaticOrigin" => some (.reading, .static)
  | _ => none

/-- The constants of the file `toks` whose value is an origin of the library,
such as `comptime Raw = MutUntrackedOrigin` (#1903). -/
def originConstants : List Tok → List (Name × Name)
  | .ident "comptime" :: .ident x :: .sym "=" :: .ident o :: .newline :: rest =>
    if (namedOrigin? o).isSome then (x, o) :: originConstants rest else originConstants rest
  | _ :: rest => originConstants rest
  | [] => []

/-- The one of `untrackedResults` that `x` stands for, if it names the origin of
memory that no variable is known to hold. -/
def untrackedName? (x : Name) : P (Option Name) := do
  match namedOrigin? (((← get).originNames.lookup x).getD x) with
  | some (k, .untracked) => pure (some (if k == .changing then "MutUntrackedOrigin" else "ImmUntrackedOrigin"))
  | _ => pure none

/-- What a pointer whose origin is a parameter `[o: …]` of the function may
do, by the bound of the parameter. -/
def originBound? (o : Name) : List Name → Option PointerKind
  | ["Origin"] => some (.same [openRoot o])
  | ["MutOrigin"] => some .changing
  | ["ImmOrigin"] => some .reading
  | _ => none

/-- Reads the path of a place in an origin, after the variable it starts
from: fields, elements at constant indices, the place that a pointer names,
`[]`, and the origin of a pointer, `.origin`. -/
def pointerPath : Nat → P (List OriginStep)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    if ← acceptSym "." then
      let .ident f ← next | fail "an origin with no field after its `.`"
      return (if f == "origin" then .origin else .field f) :: (← pointerPath fuel)
    if ← acceptSym "[" then
      if ← acceptSym "]" then return .pointee :: (← pointerPath fuel)
      let .int _ ← next | fail "an origin with an index that is no constant"
      expectSym "]"
      return .index :: (← pointerPath fuel)
    return []

/-- Reads the places of `origin_of(…)`, after its `(` and up to its `)`. -/
def pointerPlaces : Nat → P (List OriginPart)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    if ← acceptSym ")" then return []
    let .ident x ← next | fail "the origin of a value that is not a place"
    -- The origin of memory that no variable holds adds no place.
    let ps ← match namedOrigin? x with
      | some (_, .untracked) => pure []
      | some _ => fail s!"`{x}` among the places of an origin"
      | none => do pure [⟨x, ← pointerPath fuel⟩]
    if ← acceptSym "," then return ps ++ (← pointerPlaces fuel)
    expectSym ")"
    return ps

/-- Reads an origin, and what a pointer that has it may do as far as the
origin alone tells. -/
def pointerOrigin (fuel : Nat) : P (PointerKind × PointerOrigin) := do
  let .ident x ← next | fail "an origin that is no name"
  if x == "_" then return (.inferred, .open)
  if x == "origin_of" && (← acceptSym "(") then
    let ps ← pointerPlaces fuel
    return if ps.isEmpty then (.reading, .untracked) else (.inferred, .parts ps)
  let named := ((← get).originNames.lookup x).getD x
  if let some o := namedOrigin? named then return o
  if ← atSym "." then return (.inferred, .parts [⟨x, ← pointerPath fuel⟩])
  let kind := ((← get).originParams.lookup x).getD .inferred
  return (kind, .parts [⟨openRoot x, []⟩])

/-- Reads the arguments of a pointer type after its `[` and up to its `]`:
`inner` reads the type of the target, and `written` says what the pointer's
name or its `mut` gives. A type with no origin is none. -/
def pointerArgs (written : PointerKind) (inner : P Ty) (fuel : Nat) : P (Ty × Option Ty) := do
  let t ← inner
  unless ← acceptSym "," do
    expectSym "]"
    return (t, none)
  if (← peek) == some (.ident "origin") then
    let _ ← next
    expectSym "="
  let (kind, o) ← pointerOrigin fuel
  expectSym "]"
  return (t, some (.listIter t (.pointer (if written == .inferred then kind else written) o)))

/-- The names of these types that a program needs whose file imports the names
`imports` and declares those that `declared` says: all, since the text of a type
says what it may do, or none. -/
def opaqueImports (imports : List Name) (declared : Name → Bool) : List Name :=
  let names := (opaqueNames.map (·.1)).filter (!declared ·)
  if names.any imports.contains then names else []

/-- Reads the origin that the type `s` of a text for C or of an opaque pointer
has in brackets, if it has one, when the file imports `s` (#2086). -/
def foreignPointer? (s : Name) (fuel : Nat) : P (Option Ty) := do
  let shape := if s == foreignTextName then some (foreignText, PointerKind.reading) else
    (opaqueNames.lookup s).map (.noneType, ·)
  let some (t, written) := shape | return none
  if !(← get).imports.contains s && !(← get).library then return none
  let (kind, o) ← if ← acceptSym "[" then do
      let found ← pointerOrigin fuel
      expectSym "]"
      pure found
    else pure (PointerKind.inferred, PointerOrigin.open)
  return some (.listIter t (.pointer (if written == .inferred then kind else written) o))

/-- Whether the name `x` where the parser stands has brackets after it, and is
that of no variable. -/
def bracketsFollow (x : Name) : P Bool := do
  pure ((← peek2) == some (.sym "[") && !(← get).locals.contains x)

/-- Whether the name `x` where the parser stands begins one of these types with
an origin in brackets. -/
def foreignHere (x : Name) : P Bool := do
  pure ((x == foreignTextName || (opaqueNames.lookup x).isSome) && (← get).imports.contains x && (← bracketsFollow x))

/-- Reads the call of such a type `x`, with `type` and `args` as the readers of
a type and of arguments, up to the closing `)`. -/
def foreignMade (x : Name) (type : P Ty) (args : P (List Expr)) : P Expr := do
  let t ← type
  expectSym "("
  let es ← args
  pure (if x == foreignTextName then .call x es else .list t es)

/-- Reads what the method `m` of a pointer takes in brackets, after its `[`,
and gives the type of the pointer that it makes, with what stays as it was
left open (`castMethods`). -/
def pointerCast (m : Name) (type : P Ty) (fuel : Nat) : P Ty := do
  let t ← match m with
    | "unsafe_bitcast" => do pure (Ty.listIter (← type) (.pointer .inferred .open))
    | "unsafe_origin_cast" => do
      let (k, o) ← pointerOrigin fuel
      pure (Ty.listIter .unknown (.pointer k o))
    | _ =>
      if ← acceptKw "True" then pure (Ty.listIter .unknown (.pointer .changing .open)) else
      if ← acceptKw "False" then pure (Ty.listIter .unknown (.pointer .reading .open)) else
      fail "a cast of what a pointer may do that is no literal"
  expectSym "]"
  return t

/-- The type `t` before the arguments of a pointer's initializer, where
`Pointer[T]` leaves the origin to the place. -/
def pointerApplied (t : Ty) : Ty :=
  match t with
  | .fn (.cons _ _ u .nil) r _ =>
    if appliedGeneric? r == some "Pointer" then .listIter u (.pointer .inferred .open) else t
  | t => t

/-- Reads the ordering in brackets after the operation `m` of an `Atomic`, or
after `fence`, and gives its number: `Ordering.acquire`, or `.acquire` where
the name of the parameter says what it is (#2069). -/
def orderingArgument (m : Name) : P Int := do
  expectSym "["
  if m != "fence" then
    expectKw "ordering"
    expectSym "="
  if !(← atSym ".") then expectKw "Ordering"
  expectSym "."
  let some (.ident x) ← peek | fail "expected the name of an ordering"
  let _ ← next
  expectSym "]"
  let some k := orderings.lookup x | fail s!"outside the subset: the ordering `{x}`"
  if (m == "load" && (k == 2 || k == 3)) || (m == "store" && (k == 1 || k == 3)) || (m == "fence" && k == 0) then
    fail s!"outside the subset: `{m}` with the ordering `{x}`"
  pure k

/-- Whether the ordering of the operation `m` of an `Atomic` comes next. A name
that is no ordering is read as an index, as `Ordering` has no such member. -/
def orderingNext (m : Name) : P Bool := do
  if !(atomicOperations.contains m && (← atSym "[") && (← peek2) == some (.ident "ordering")) then return false
  let last : Option Tok := ((← get).toks.takeWhile (·.tok != .sym "]")).getLast?.map (·.tok)
  let some (.ident x) := last | return true
  pure (orderings.lookup x).isSome

/-- Whether the name `x`, which comes next, is `fence` of the library. -/
def fenceNext (x : Name) : P Bool := do
  pure (x == "fence" && (← get).imports.contains x && !(← get).locals.contains x)

/-- Reads `fence[Ordering.x]()`, whose callee is a function of numbers. -/
def fenceCall : P Expr := do
  let _ ← next
  let k ← if ← atSym "[" then orderingArgument "fence" else pure 4
  expectSym "("
  expectSym ")"
  pure (.call (numberCallee "fence" (.int .int)) [.int k])

/-- Whether the conversion `x.cast[DType.int8]()`, which is `Int8(x)`, goes on
with its brackets after the name `m`, which is `cast` then (#1028). -/
def castNext (m : Name) : P Bool := do
  pure (m == "cast" && !(← get).ownCast && (← atSym "[") && [some (.ident "DType"), some (.sym ".")].contains (← peek2))

end MojoGrimoire.Parse
