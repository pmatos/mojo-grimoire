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

/-- The origin parameters among the tokens `toks` of the parameters in brackets
of a struct, up to its `]`, each with what a pointer with it may do; none when
one is no origin parameter. The parameter `m` of
`[m: Bool, //, o: Origin[mut=m]]` goes with its origin. -/
def heldParams (toks : List Tok) (muts : List Name) : Nat → Option (List (Name × PointerKind))
  | 0 => none
  | fuel + 1 =>
    let own (o : Name) := "Self." ++ o
    let more (rest : List Tok) (p : Name × PointerKind) := match rest with
      | .sym "]" :: _ => some [p]
      | .sym "," :: rest => (heldParams rest muts fuel).map (p :: ·)
      | _ => none
    match toks with
    | .ident m :: .sym ":" :: .ident "Bool" :: .sym "," :: .sym "//" :: .sym "," :: rest =>
      heldParams rest (m :: muts) fuel
    | .ident o :: .sym ":" :: .ident "Origin" :: .sym "[" :: .ident "mut" :: .sym "=" :: .ident m :: .sym "]" :: rest =>
      if m == "True" then more rest (o, .changing) else if m == "False" then more rest (o, .reading)
      else if muts.contains m then more rest (o, .same [openRoot (own o)]) else none
    | .ident o :: .sym ":" :: .ident b :: rest => (originBound? (own o) [b]).bind fun k => more rest (o, k)
    | _ => none

/-- The structs that the tokens `toks` declare with origin parameters and no
others, `struct V[o: Origin]`. A type may name one before its declaration. -/
def heldStructsOf : List Tok → List (Name × List (Name × PointerKind))
  | .ident "struct" :: .ident s :: .sym "[" :: rest =>
    ((heldParams rest [] rest.length).map (s, ·)).toList ++ heldStructsOf rest
  | _ :: rest => heldStructsOf rest
  | [] => []

/-- Reads the rest of the name of an origin that starts with `x`: `Self.o` is
the origin parameter `o` of the struct being read. -/
def originName (x : Name) : P Name := do
  if x != "Self" then return x
  let some (.ident o) ← peek2 | return x
  let whole := "Self." ++ o
  unless (← get).ownOrigins.any (·.1 == whole) do return x
  let _ ← next
  let _ ← next
  return whole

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
    let x ← originName x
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

/-- The origin that the origin parameter `x` stands for, with what `kind` says
that a pointer with it may do. One that no pointer among the function's
parameters has stands for the places passed for the parameters with it
(`PState.sharedParams`). -/
def paramOrigin (x : Name) (kind : PointerKind) : P (PointerKind × PointerOrigin) := do
  match (← get).sharedParams.lookup x with
  | some ps => return (if kind matches .same _ then .inferred else kind, .parts (ps.map (⟨·, []⟩)))
  | none => return (kind, .parts [⟨openRoot x, []⟩])

/-- Reads an origin, and what a pointer that has it may do as far as the
origin alone tells. -/
def pointerOrigin (fuel : Nat) : P (PointerKind × PointerOrigin) := do
  let .ident x ← next | fail "an origin that is no name"
  let x ← originName x
  if x == "_" then return (.inferred, .open)
  if x == "origin_of" && (← acceptSym "(") then
    let ps ← pointerPlaces fuel
    return if ps.isEmpty then (.reading, .untracked) else (.inferred, .parts ps)
  if let some o := namedOrigin? x then return o
  if ← atSym "." then return (.inferred, .parts [⟨x, ← pointerPath fuel⟩])
  paramOrigin x (((← get).originParams.lookup x).getD .inferred)

/-- Reads the origin of a view and the `]` after it, when it is an origin
parameter, `o` or `Self.o`, and nothing for any other. The origin of a view of a
`text` only reads, and what a caller passes never gives it to a parameter
that may change what it names. -/
def namedByParam (fuel : Nat) (text : Bool := false) : P (Option (PointerKind × PointerOrigin)) := do
  let next4 : List Tok := ((← get).toks.take 4).map (·.tok)
  let named? : Option Name := match next4 with
    | .ident x :: .sym "]" :: _ => some x
    | [.ident "Self", .sym ".", .ident o, .sym "]"] => some ("Self." ++ o)
    | _ => none
  let known := (← get).originParams
  unless named?.any fun x => (known.lookup x).isSome do return none
  let (k, o) ← pointerOrigin fuel
  expectSym "]"
  let reads := !text || k == .reading
  return some (k, if reads then o else .parts (o.places.map fun p => { p with steps := p.steps ++ [.mut false] }))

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

/-- Reads the origins of a struct with the origin parameters `os`, after its
`[` and up to its `]`, after those `read`: in their order, or by name,
`o=origin_of(a)`. `...` leaves the rest open, as leaving them out does. -/
def heldArgs (os : List (Name × PointerKind)) (fuel : Nat) (read : List (Name × HeldOrigin)) :
    Nat → P (List (Name × HeldOrigin))
  | 0 => fail "an origin too many"
  | n + 1 => do
    if read.isEmpty && (← acceptSym "]") then return read
    if ← acceptSym "..." then
      expectSym "]"
      return read
    let name? ← match (← peek), (← peek2) with
      | some (.ident x), some (.sym "=") => do
        let _ ← next
        let _ ← next
        pure (os.find? (·.1 == x))
      | _, _ => pure os[read.length]?
    let some (x, k) := name? | fail "an origin for no parameter"
    let (l, o) ← pointerOrigin fuel
    let read := read ++ [(x, if k matches .same _ then l else k, o)]
    if ← acceptSym "," then heldArgs os fuel read n else
      expectSym "]"
      if read.length < os.length then fail "a struct with an origin parameter left out"
      return read

/-- Reads the type of a value of the struct `s`, which has the origin
parameters `os`, after its name: `V[o]`, or `V`, which leaves the origins to
the value. -/
def heldType? (s : Name) (os : List (Name × PointerKind)) (fuel : Nat) : P Ty := do
  let given ← if ← acceptSym "[" then heldArgs os fuel [] (os.length + 2) else pure []
  return .struct (heldName s (os.map fun (x, k) =>
    (given.lookup x).getD (if k matches .same _ then .inferred else k, .open)))

/-- The type of `Self` in the struct `s` being read. -/
def selfType (s : Name) : P Ty := do
  return .struct (heldName s (← (← get).ownOrigins.mapM fun (o, k) => paramOrigin o k))

/-- The type `t` before the arguments of a pointer's initializer, where
`Pointer[T]` leaves the origin to the place. -/
def pointerApplied (t : Ty) : Ty :=
  match t with
  | .fn (.cons _ _ u .nil) r _ =>
    if appliedGeneric? r == some "Pointer" then .listIter u (.pointer .inferred .open) else t
  | t => t

/-- The callee of `Span[T](x)`, whose first argument is the empty list of the
view's type and whose second is `x`. -/
def typedSpan : Name := "$span"

/-- The type `t` before the arguments of a view's initializer, where `Span[T]`
leaves the origin to the value. `access` is what the view's name or its `mut`
says. -/
def viewApplied (access : ViewAccess) (t : Ty) : Ty :=
  match t with
  | .fn (.cons _ _ u .nil) r _ => if appliedGeneric? r == some "Span" then .listIter u (.view access) else t
  | t => t

end MojoGrimoire.Parse
