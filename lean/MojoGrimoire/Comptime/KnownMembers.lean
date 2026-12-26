import MojoGrimoire.Comptime.MethodConstants
import MojoGrimoire.Comptime.Construct
import MojoGrimoire.Comptime.DefaultMethods
import MojoGrimoire.Comptime.Promises
import MojoGrimoire.Comptime.TypeArguments
import MojoGrimoire.Comptime.CopiedPlaces

/-!
What generic code cannot do with a member of a type parameter although it
knows the type or the bounds of it (#2057).

With `comptime E = Int` in a trait, a value of the type `T.E` is an `Int` and
an `Int` is a `T.E`, but `T.E` keeps its own name where nothing is converted:
no literal of a number converts to it, `T.E(3)` finds no initializer, and
`List[T.E]` is a list of a type of which nothing is known, so that none of the
methods is there that asks something of the elements. Without a value, what a
method gives as `Self.E` has the bounds that the trait of the method knows,
also after it was stored in a variable
(`tests/sweep/associated-types/README.md`, points 9 and 11).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type that the member `m` of the library type of the value `p` is, so that a call
of it makes a value: `xs.T(4)` on a list `xs` (#1597). -/
def calledType? (sc : Scope) (p : Place) (m : Name) : M (Option Ty) := do
  unless typeMemberNamed m do return none
  let some t ← typeOf sc (.place p) | return none
  match libraryMember? (← get) t m with
  | some (.type u) => pure (some u)
  | _ => pure none

/-- The type that a trait gives the member that `t` names, as `T.E`, where `T` is
a type parameter, or `Self` in a trait. -/
def fixedMember? (r : Reader) (sc : Scope) (t : Ty) : M (Option Ty) := do
  unless (← get).checking do return none
  let .struct s := t | return none
  -- A constant may name the member.
  let s := match sc.names.lookup s with
    | some (.later _ _ (.place p) ..) => Print.placeText p
    | _ => s
  if s.contains '[' || s.contains '(' then return none
  let parts := s.splitOn "."
  if parts.length < 2 then return none
  let some (.type (.struct a)) ← r.known sc (.var (".".intercalate parts.dropLast)) | return none
  if !isArchetype (← get).out a then return none
  match ← r.ty { sc with static := true } t with
  | .struct x => pure (if x.startsWith "$" || isArchetype (← get).out x then none else some (.struct x))
  | u => pure (some u)

/-- Whether the type `t` applies a generic type of the library to a member that
a trait fixes (`fixedMember?`). -/
def holdsFixed (r : Reader) (sc : Scope) (t : Ty) : M Bool :=
  match t with
  | .list u | .array u _ => return (← fixedMember? r sc u).isSome
  | .fn ps g _ => do
    if (appliedGeneric? g).isNone then return false
    ps.toList.anyM fun (_, _, u) => return (← fixedMember? r sc u).isSome
  | _ => pure false

/-- The literal that the expression `e` of the program is, if it is one. -/
def givenLiteral? (r : Reader) (sc : Scope) (e : Expr) : M (Option Ty) := do
  match (r.expr sc e).run (← get) with
  | .ok (e, _) => pure (literalType? e)
  | .error _ => pure none

/-- Rejects the value `e` where the type `t`, as written, is that of a member
that a trait fixes, or holds one: a literal of a number does not convert to it,
and to make a list or an `Optional` of values needs what is not known. -/
def refuseFixed (r : Reader) (sc : Scope) : Ty → Expr → M Unit
  | .list (.list t), .list _ es => es.forM (refuseFixed r sc (.list t))
  | .list t, .list u [] => do
    -- `List[T.E]()` is no literal.
    if u != .list t && (← fixedMember? r sc t).isSome then reject sc (.unprovenConstraint "__init__")
  | .list t, .list _ es => es.forM (element t)
  | .array t _, .list _ es => es.forM (element t)
  | .fn ps g _, e => do
    let ts := ps.toList.map (·.2.2)
    match appliedGeneric? g, ts, e with
    | some "Tuple", ts, .call "$tuple" es => (ts.zip es).forM fun (t, e) => element t e
    | some "Optional", [t], e =>
      if e == .place (.var "None") then return
      if let some u ← fixedMember? r sc t then
        if (← givenLiteral? r sc e).isSome || (← typeOf sc e) == some u then element t e
    | _, _, _ => pure ()
  | t, e => value t e
where
  value (t : Ty) (e : Expr) : M Unit := do
    let some u ← fixedMember? r sc t | return
    if u matches .num _ then
      if let some l ← givenLiteral? r sc e then reject sc (.typeMismatch t l)
    unless u matches .num _ | .bool do return
    -- What is known at compile time is no value of the running program here.
    let known ← match e with
      | .bool _ => pure true
      | .call "Int" [a] => pure (Print.tyText u == "Int" && (literalType? a).isSome)
      | .place p => pure ((← r.known sc p) matches some (.value ..))
      | _ => pure false
    if known then reject sc (.typeAsValue "")
  element (t : Ty) (e : Expr) : M Unit := do
    value t e
    if (← fixedMember? r sc t).isSome then reject sc (.unprovenConstraint "__init__")

/-- What the variable `x` has beside its type in the program: its type as written,
and the bounds that its value lacks (`Scope.seen`). -/
def seenAs (sc : Scope) (x : Name) : Ty × List Name := (sc.seen.lookup x).getD (.unknown, [])

/-- The bounds that the value of `e` lacks although its type in the program has
them (`hiddenBounds`). -/
def lackedBy (r : Reader) (sc : Scope) : Expr → M (List Name)
  | .method q m _ => do
    let some (.struct a) ← typeOf sc (.place q) | return []
    let st ← get
    pure (((findStruct st.out a).filter (·.archetype)).elim [] (hiddenBounds st.source · m))
  | .place (.var x) => return if ← holdsFixed r sc (seenAs sc x).1 then ["Writable"] else (seenAs sc x).2
  | .place (.index (.var x) _) => pure (seenAs sc x).2
  | .place (.index (.deref _ e) _) => lackedBy r sc e
  | _ => pure []

/-- Rejects the assignment of `e` to the variable at `p` as `refuseFixed` does. -/
def refuseAssigned (r : Reader) (sc : Scope) (p : Place) (e : Expr) : M Unit := do
  unless (← get).checking do return
  match p with
  | .var x => refuseFixed r sc (seenAs sc x).1 e
  | .index (.var x) _ => match (seenAs sc x).1 with
    | .list t | .array t _ => refuseFixed r sc t e
    | _ => pure ()
  | .field (.var "self") f => do
    let some (.type (.struct x)) := sc.names.lookup "Self" | return
    let some (s, _) := (← get).structs.lookup (heldStruct x) | return
    if let some t := (← sourceStruct? s).bind (·.fields.lookup f) then refuseFixed r sc t e
  | _ => pure ()

/-- The scope `sc` after the variable `x` was declared with the type `t` and the
value `written`, both as written, where `e` is that value as read. A list of elements
that lack a bound is of another type than one of those that have it. -/
def withSeen (r : Reader) (sc : Scope) (x : Name) (t : Ty) (written e : Option Expr) : M Scope := do
  unless (← get).checking do return sc
  noteDeclared sc x
  let t := match t, written with
    | .unknown, some (.list u _) => u
    | .unknown, some (.listInit u _) => .list u
    | t, _ => t
  let lacked ← if t matches .unknown | .list _ then e.elim (pure []) (lackedBy r sc) else pure []
  if !lacked.isEmpty && t matches .list _ then reject sc (.typeMismatch t .unknown)
  pure { sc with seen := (x, t, lacked) :: sc.seen }

/-- Whether the methods of lists named `m` ask nothing of the elements. -/
def needsNothing (m : Name) : Bool := ["__getitem__", "__len__", "__iter__", "unsafe_ptr", "capacity"].contains m

/-- Rejects a call of the method `m` of a value at `p` that two traits give its
struct: the error is found there when nothing found it before. -/
def refuseDouble (r : Reader) (sc : Scope) (p : Place) (m : Name) : M Unit := do
  let st ← get
  let gives (sd : StructDecl) : Bool := sd.trait && sd.methods.any (·.name == m)
  if !st.checking || !st.source.structs.any gives then return
  let some (.struct x) ← typeOf sc (.place (← r.place sc p)) | return
  let some sd ← sourceStruct? ((st.structs.lookup x).elim x (·.1)) | return
  if sd.trait then return
  if let some e := (← doubleDefaults sd).lookup m then reject sc e

/-- Whether the place `p` names one function that lacks its parameters in brackets, or one such method
after its type. -/
def namesOpenFunction (r : Reader) (sc : Scope) (p : Place) : M Bool := do
  match p, ← r.known sc p with
  | .var _, some (.family g ..) => return (← get).source.funs.countP (·.name == g) == 1
  | .field .., none => return ((← openMethodError? r sc p) matches some (.arityMismatch ..))
  | _, _ => return false

/-- Whether nothing can be transferred out of the place `p`: an element of a pack, a function without its
parameters, a method that nothing calls, or what starts with a member `.c` of the type that is expected (#1819), where no value lies in
memory. -/
def hasNoPlace (r : Reader) (sc : Scope) (p : Place) : M Bool := do
  if placeStartsExpected p || (← namesOpenFunction r sc p) then return true
  if let .index q _ := p then if (← r.known sc q) matches some (.pack ..) then return true
  return (← uncalledReference? r sc p).isSome

/-- Rejects a call of the method `m` with the arguments `args` of a variable at
`p` whose type holds a member that a trait fixes: what the method asks of the
elements is not known. A function without its parameters has no methods, and a
type without them does not copy itself. -/
def refuseHeld (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M Unit := do
  if ← namesOpenFunction r sc p then
    if (sliceOf m).isSome then
      for a in args do
        if let some why@(.unknownVariable _) ← r.wrong sc a then reject sc why
      reject sc (.typeMismatch .int .unknown)
    reject sc (if m == "__getitem__" then .arityMismatch (placeRoot p) 1 0 else .unknownAttribute (placeRoot p) m)
  if m == "copy" then if let some (.family g ..) ← r.known sc p then if let some sd ← sourceStruct? g then
    reject sc (if sd.copying == .none then uncopyable (.struct g) else .arityMismatch g 1 0)
  refuseDouble r sc p m
  let .var x := p | return
  unless (← get).checking do return
  let .list t := (seenAs sc x).1 | return
  if needsNothing m || (← fixedMember? r sc t).isNone then return
  args.getLast?.forM (refuseFixed r sc t)
  reject sc (.unprovenConstraint m)

/-- Calls the member `m` that `k` gives the type `t`. What a trait asks for is
no function that a call can name, and the type of a number that a trait fixes
has no initializer there. -/
def callMember (r : Reader) (sc : Scope) (t : Ty) (m call : Name) (k : Meaning) (args : List Expr) : M Expr := do
  if isArchetype (← get).out (Print.tyText t) then
    match k with
    | .value _ (.fn ..) => return ← erroneous sc (.noMatchingMethod m)
    | .type u@(.num _) => if (← get).checking then return ← erroneous sc (.noMatchingInit u)
    | _ => pure ()
  callOf r sc m call k args

end MojoGrimoire.Comptime
