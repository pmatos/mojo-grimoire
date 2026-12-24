import MojoGrimoire.Core.Tuple
import MojoGrimoire.Parse.Monad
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
  | "ImmUnsafeAnyOrigin" | "ImmAnyOrigin" => some (.reading, .any)
  | "ImmStaticOrigin" => some (.reading, .static)
  | _ => none

/-- What a pointer whose origin is a parameter `[o: …]` of the function may
do, by the bound of the parameter. -/
def originBound? (o : Name) : List Name → Option PointerKind
  | ["Origin"] => some (.same [openRoot o])
  | ["MutOrigin"] => some .changing
  | ["ImmOrigin"] => some .reading
  | _ => none

/-- What the bound `Origin[mut=m]` of the origin parameter `o`, read as the
type `t`, says that a pointer may do, and the parameter `m` that it names
beside `True` and `False`. -/
def mutBound? (o : Name) (t : Ty) : Option (PointerKind × Option Name) :=
  match t with
  | .struct s =>
    if !(s.startsWith "Origin[mut=" && s.endsWith "]") then none else
    match ((s.drop 11).dropEnd 1).toString with
    | "True" => some (.changing, none)
    | "False" => some (.reading, none)
    | m => if Name.isIdentifier m then some (.same [openRoot o], some m) else none
  | _ => none

/-- The place that the origin parameter `o` stands for, with what its bound
says of changes to it. -/
def paramPlace (o : Name) (kind : PointerKind) : OriginPart :=
  ⟨openRoot o, match kind with
    | .changing => [.mut true]
    | .reading => [.mut false]
    | _ => []⟩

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

/-- Reads the places of the origin of a reference, `ref [a, b.x]`, after its `[`
and up to its `]`. The origin of a view `s`, among the names `views`, is
written `s.origin`: `s` itself is the place of the view, which the model does
not follow (#1225). -/
def refPlaces (views : List Name) : Nat → P (List OriginPart)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    let .ident x ← next | fail "an origin that is no name"
    if (namedOrigin? x).isSome then fail s!"the origin `{x}` of a reference"
    let ps ← if x == "origin_of" && (← atSym "(") then do
        expectSym "("
        pointerPlaces fuel
      else if views.contains x then do
        expectSym "."
        expectKw "origin"
        pure [⟨x, []⟩]
      else if let some kind := (← get).originParams.lookup x then pure [paramPlace x kind]
      else do pure [⟨x, ← pointerPath fuel⟩]
    if ← acceptSym "," then return ps ++ (← refPlaces views fuel)
    expectSym "]"
    return ps

/-- Reads an origin, and what a pointer that has it may do as far as the
origin alone tells. An origin parameter that no pointer among the function's
parameters has stands for the places passed for the parameters with it
(`PState.sharedParams`). -/
def pointerOrigin (fuel : Nat) : P (PointerKind × PointerOrigin) := do
  let .ident x ← next | fail "an origin that is no name"
  if x == "_" then return (.inferred, .open)
  if x == "origin_of" && (← acceptSym "(") then
    let ps ← pointerPlaces fuel
    return if ps.isEmpty then (.reading, .untracked) else (.inferred, .parts ps)
  if let some o := namedOrigin? x then return o
  if ← atSym "." then return (.inferred, .parts [⟨x, ← pointerPath fuel⟩])
  let { originParams, sharedParams, .. } ← get
  let kind := (originParams.lookup x).getD .inferred
  match sharedParams.lookup x with
  | some ps => return (if kind matches .same _ then .inferred else kind, .parts (ps.map (⟨·, []⟩)))
  | none => return (kind, .parts [⟨openRoot x, []⟩])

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

/-- The type `t` before the arguments of a pointer's initializer, where
`Pointer[T]` leaves the origin to the place. -/
def pointerApplied (t : Ty) : Ty :=
  match t with
  | .fn (.cons _ _ u .nil) r _ =>
    if appliedGeneric? r == some "Pointer" then .listIter u (.pointer .inferred .open) else t
  | t => t

end MojoGrimoire.Parse
