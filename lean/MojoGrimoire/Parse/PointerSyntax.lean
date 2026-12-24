import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Parse.Brackets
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

/-- The tokens `toks` up to the `]` that ends them, parted at the commas outside
other brackets, where `part` is the part so far, the last token first, and
`depth` the number of open brackets in it. -/
def bracketParts (part : List Tok) (depth : Nat) : List Tok → Option (List (List Tok))
  | [] => none
  | t :: ts =>
    if depth == 0 && t == .sym "]" then some [part.reverse]
    else if depth == 0 && t == .sym "," then (bracketParts [] 0 ts).map (part.reverse :: ·)
    else bracketParts (t :: part) (if [.sym "[", .sym "("].contains t then depth + 1
      else if [.sym "]", .sym ")"].contains t then depth - 1 else depth) ts

/-- The parameters of a struct whose brackets hold the parts `parts`, each with
what a pointer with it may do when it is an origin. The parameter `m` of
`[m: Bool, //, o: Origin[mut=m]]` goes with its origin. -/
def heldSlots (parts : List (List Tok)) : List HeldSlot :=
  let muts := parts.filterMap fun
    | [.ident _, .sym ":", .ident "Origin", .sym "[", .ident "mut", .sym "=", .ident m, .sym "]"] => some m
    | _ => none
  let step (slots : List HeldSlot) (part : List Tok) : List HeldSlot :=
    let place := if slots.any (·.name == "*") then CtKind.keyword else .either
    match part with
    | [.sym "//"] => slots.map fun p => { p with place := .inferred }
    | [.sym "*"] => slots ++ [⟨"*", none, .keyword⟩]
    | [.ident o, .sym ":", .ident "Origin", .sym "[", .ident "mut", .sym "=", .ident m, .sym "]"] =>
      let kind := if m == "True" then .changing else if m == "False" then .reading else .same [openRoot ("Self." ++ o)]
      slots ++ [⟨o, some kind, place⟩]
    | [.ident x, .sym ":", .ident b] =>
      if b == "Bool" && muts.contains x then slots else slots ++ [⟨x, originBound? ("Self." ++ x) [b], place⟩]
    | .sym "*" :: .ident x :: _ => slots ++ [⟨x, none, .variadic⟩]
    | .ident x :: _ => slots ++ [⟨x, none, place⟩]
    | _ => slots
  (parts.foldl step []).filter (·.name != "*")

/-- The structs that the tokens `toks` declare with origin parameters,
`struct V[T: Copyable, o: Origin]`, with all their parameters. A type may name
one before its declaration. -/
def heldStructsOf : List Tok → List (Name × List HeldSlot)
  | .ident "struct" :: .ident s :: .sym "[" :: rest =>
    let slots := ((bracketParts [] 0 rest).map heldSlots).getD []
    (if slots.any (·.kind.isSome) then [(s, slots)] else []) ++ heldStructsOf rest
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
    let untracked ← untrackedName? x
    if untracked.isNone && (namedOrigin? x).isSome then fail s!"the origin `{x}` of a reference"
    let ps ← if let some u := untracked then pure [⟨u, []⟩]
      else if x == "origin_of" && (← atSym "(") then do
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
  let named := ((← get).originNames.lookup x).getD x
  if let some o := namedOrigin? named then return o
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

/-- What the brackets after the name of a struct with origin parameters give:
its origins, by the names of their parameters, and the texts of the other
arguments, in their order (`bracketText`). -/
structure HeldArgs where
  origins : List (Name × HeldOrigin) := []
  others : List String := []
  /-- Whether `...` leaves the rest open. -/
  rest : Bool := false

/-- Reads the arguments of a struct with the parameters `slots`, after its `[`
and up to its `]`, after those `read`, of which `count` had no name: in their
order, or by name, `o=origin_of(a)`. `...` leaves the rest open, as leaving
them out does. A struct whose parameters are all origins takes all of them. -/
def heldArgs (slots : List HeldSlot) (value : P Expr) (type : P Ty) (fuel : Nat) (read : HeldArgs) (count : Nat) :
    Nat → P HeldArgs
  | 0 => fail "an origin too many"
  | n + 1 => do
    if count == 0 && read.origins.isEmpty && read.others.isEmpty && (← acceptSym "]") then return read
    if ← acceptSym "..." then
      expectSym "]"
      return { read with rest := true }
    let before := (← get).toks
    let (slot?, named) ← match (← peek), (← peek2) with
      | some (.ident x), some (.sym "=") => pure (slots.find? (·.name == x), true)
      | _, _ => pure ((slots.filter (·.place == .either))[count]?, false)
    let some slot := slot? | fail "an argument in brackets for no parameter"
    let read ← match slot.kind with
      | some k => do
        if named then
          let _ ← next
          let _ ← next
        let (l, o) ← pointerOrigin fuel
        pure { read with origins := read.origins ++ [(slot.name, if k matches .same _ then l else k, o)] }
      | none => do
        let _ ← bracketArg value type
        let taken := (before.take (before.length - (← get).toks.length)).map (·.tok)
        pure { read with others := read.others ++ [spell none (← spelledNames taken)] }
    if ← acceptSym "," then heldArgs slots value type fuel read (if named then count else count + 1) n else
      expectSym "]"
      if slots.all (·.kind.isSome) && read.origins.length < slots.length then
        fail "a struct with an origin parameter left out"
      return read

/-- Reads the type of a value of the struct `s`, which has the parameters
`slots`, some of them origins, after its name: `V[o]`, or `V`, which leaves them
to the value. The type is named by the struct with its other arguments, as in
`MojoGrimoire.Parse.bracketText`, and its origins (`heldName`). Only a `call`,
`V[T](x)`, finds what the brackets leave out with no `...`. -/
def heldType? (s : Name) (slots : List HeldSlot) (value : P Expr) (type : P Ty) (fuel : Nat) (call : Bool := false) :
    P Ty := do
  let written ← acceptSym "["
  let given ← if written then heldArgs slots value type fuel {} 0 (slots.length + 2) else pure {}
  let others := slots.filter (·.kind.isNone)
  let lacks := !call && !given.rest && slots.any fun p =>
    p.kind.isSome && p.place != .inferred && (given.origins.lookup p.name).isNone
  let whole := !given.others.isEmpty || (written && !given.rest && !others.isEmpty && others.all (·.place != .inferred))
  let base := if whole then s ++ "[" ++ ", ".intercalate given.others ++ "]" else s
  let left := slots.filterMap fun p => p.kind.map fun k => (p.name, if k matches .same _ then .inferred else k, PointerOrigin.open)
  -- A type that leaves out what nothing gives it is none that a value has.
  if written && lacks then return .struct (heldName (s ++ "[]") (left.map (·.2)))
  return .struct (heldName base (left.map fun (x, o) => (given.origins.lookup x).getD o))

/-- The type of `Self` in the struct `s` being read. -/
def selfType (s : Name) : P Ty := do
  return .struct (heldName s (← (← get).ownOrigins.mapM fun (o, k) => paramOrigin o k))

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
