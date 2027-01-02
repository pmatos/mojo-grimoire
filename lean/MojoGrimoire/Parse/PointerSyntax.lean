import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.WrittenOrigins
import MojoGrimoire.Parse.BoundArguments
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
memory that no variable is known to hold, or of what never dies. -/
def untrackedName? (x : Name) : P (Option Name) := do
  match namedOrigin? (((← get).originNames.lookup x).getD x) with
  | some (k, .untracked) => pure (some (if k == .changing then "MutUntrackedOrigin" else "ImmUntrackedOrigin"))
  | some (_, .static) => pure (some "ImmUntrackedOrigin")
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

/-- The origin parameters, `[o: Origin]`, among the parameters in brackets `ps`, each with what a
pointer with it may do, and the others. The parameter `m` of `[m: Bool, //, o: Origin[mut=m]]` goes with them. -/
def splitOrigins (ps : List CtParam) : List (Name × PointerKind) × List CtParam :=
  let bound (p : CtParam) : Option (PointerKind × Option Name) :=
    if p.default.isSome then none
    else if p.ty == .unknown then (originBound? p.name p.bounds).map (·, none) else mutBound? p.name p.ty
  let muts := ps.filterMap fun p => (bound p).bind (·.2)
  (ps.filterMap fun p => (bound p).map (p.name, ·.1),
    ps.filter fun p => (bound p).isNone && !(muts.contains p.name && p.bounds == ["Bool"]))

/-- Reads the origin in brackets after the `ref` of a parameter of a function type, if one is written: `_`, or a
parameter of the type. -/
def refOrigin : P Unit := do
  unless ← acceptSym "[" do return
  let .ident x ← next | fail "an origin that is no name"
  unless x == "_" || ((← get).originParams.lookup x).isSome do fail s!"the origin `{x}` in a function type"
  expectSym "]"

/-- Whether a function type with the parameters `origins` and `others` in brackets means the same with `_` for each
origin, where `written` is what follows the brackets. The parameters with no name come after those in brackets, so the
only origin in brackets stands in one place, before every `_` and every other `ref`. -/
def originsComeFirst (origins : List (Name × PointerKind)) (others : List CtParam) (written : List Tok) : Bool :=
  match origins with
  | [] => true
  | [(o, _)] =>
    let before := written.takeWhile (· != .ident o)
    let before := match before.reverse with
      | .sym "[" :: .ident "ref" :: rest => rest
      | rest => rest
    others.isEmpty && written.count (.ident o) ≤ 1 && !before.contains (.ident "_") && !before.contains (.ident "ref")
  | _ => false

/-- The type `t` of a parameter of a function type with the origin parameters `own`, each of which is left
to the argument, as `_` is. -/
def withOpenOrigins (own : List (Name × PointerKind)) (t : Ty) : Ty :=
  Check.mapOrigins (fun k o => match o with
    | .parts [⟨x, _⟩] => if own.any (openRoot ·.1 == x) then (if k matches .same _ then .inferred else k, .open) else (k, o)
    | o => (k, o)) t

/-- Reads the rest of the name of an origin that starts with `x`: `Self.o` is
the origin parameter `o` of the struct being read, and so is `self.o` with nothing after it. -/
def originName (x : Name) : P Name := do
  let ends := (((← get).toks.drop 2).head?.map (·.tok)).any fun k => k == .sym "]" || k == .sym ","
  if x != "Self" && !(x == "self" && ends) then return x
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
from: fields, elements, the place that a pointer names,
`[]`, and the origin of a pointer, `.origin`. -/
def pointerPath : Nat → P (List OriginStep)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    if ← acceptSym "." then
      let .ident f ← next | fail "an origin with no field after its `.`"
      return (if f == "origin" then .origin else .field f) :: (← pointerPath fuel)
    if ← acceptSym "[" then
      if ← acceptSym "]" then return .pointee :: (← pointerPath fuel)
      return (← originIndex fuel) :: (← pointerPath fuel)
    return []

/-- Reads the places of `origin_of(…)`, after its `(` and up to its `)`. -/
def pointerPlaces : Nat → P (List OriginPart)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    if ← acceptSym ")" then return []
    let literal ← literalOrigin?
    let x ← if let some x := literal then pure x else name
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
  if let some x ← literalOrigin? then return (.inferred, .parts [⟨openRoot x, []⟩])
  let .ident x ← next | fail "an origin that is no name"
  if ← appliedOrigin? x then return (.inferred, .parts [⟨openRoot x, []⟩])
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
parameter, `o` or `Self.o`, or that of what any variable holds, and nothing for any other. The origin of a view of a
`text` only reads, and what a caller passes never gives it to a parameter
that may change what it names. -/
def namedByParam (fuel : Nat) (text : Bool := false) : P (Option (PointerKind × PointerOrigin)) := do
  let next4 : List Tok := ((← get).toks.take 4).map (·.tok)
  let named? : Option Name := match next4 with
    | .ident x :: .sym "]" :: _ => some x
    | [.ident "Self", .sym ".", .ident o, .sym "]"] => some ("Self." ++ o)
    | _ => none
  let known := (← get).originParams
  let names := (← get).originNames
  let anywhere (x : Name) : Bool := namedOrigin? ((names.lookup x).getD x) matches some (_, .any)
  unless named?.any fun x => (known.lookup x).isSome || anywhere x do return none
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
  /-- Whether more stand without a name than the struct takes. -/
  many : Bool := false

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
    let some slot := slot? |
      if named || slots.any (·.kind.isNone) then fail "an argument in brackets for no parameter"
      let _ ← pointerOrigin fuel
      expectSym "]"
      return { read with many := true }
    let read ← match slot.kind with
      | some k => do
        if named then
          let _ ← next
          let _ ← next
        let (l, o) ← pointerOrigin fuel
        -- What the origin itself lets the value change shows whether it fits `[o: MutOrigin]`.
        let kind := if k matches .same _ || (k == .changing && o != .open) then l else k
        pure { read with origins := read.origins ++ [(slot.name, kind, o)] }
      | none => do
        let _ ← bracketArg value type
        let taken := (before.take (before.length - (← get).toks.length)).map (·.tok)
        let text := spell none (← spelledNames taken)
        if slot.place != .positional then pure { read with others := read.others ++ [text] } else
        unless text.endsWith ".generic" do fail "another address space"
        pure read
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
  let base := if given.many then s ++ "[0]" else if whole then s ++ "[" ++ ", ".intercalate given.others ++ "]" else s
  let left := slots.filterMap fun p => p.kind.map fun k => (p.name, if k matches .same _ then .inferred else k, PointerOrigin.open)
  -- A type that leaves out what nothing gives it is none that a value has.
  if written && lacks then return .struct (heldName (s ++ "[]") (left.map (·.2)))
  let t := Ty.struct (heldName base (left.map fun (x, o) => (given.origins.lookup x).getD o))
  if call then return t
  boundArgument t (if written then Print.insideText t (Print.tyText t) else s) (named := !written)

/-- The type of `Self` in the struct `s` being read. -/
def selfType (s : Name) : P Ty := do
  return .struct (heldName s (← (← get).ownOrigins.mapM fun (o, k) => paramOrigin o k))

/-- Reads the origin that the type `s` of a text for C or of an opaque pointer
has in brackets, if it has one, when the file imports `s` (#2086). -/
def foreignPointer? (s : Name) (fuel : Nat) : P (Option Ty) := do
  let shape := if s == foreignTextName then some (foreignText, PointerKind.reading) else
    (opaqueNames.lookup s).map (noneTy, ·)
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

/-- Whether the conversion `x.cast[DType.int8]()`, which is `SIMD[DType.int8](x)`, goes on
with its brackets after the name `m`, which is `cast` then (#1028). -/
def castNext (m : Name) : P Bool := do
  pure (m == "cast" && !(← get).ownCast && (← atSym "[") && [some (.ident "DType"), some (.sym ".")].contains (← peek2))

end MojoGrimoire.Parse
