import MojoGrimoire.Core.Range
import MojoGrimoire.Core.System
import MojoGrimoire.Interp.AddressBook
import MojoGrimoire.Interp.Pausing
import MojoGrimoire.Check.Cycles
import MojoGrimoire.Check.Quick.Callees
import MojoGrimoire.Check.Places

/-!
The machine that runs a program: a store of locations, the lines printed so
far, and the ways a run can stop early.

Every variable lives at a location of the store. A reference is a location
with a path to a part of its value, so that a `read`, `mut` or `ref`
argument and a `ref` binding name the very place they were given, and a
change through them is a change to that place. Locations are never reused.

The evaluator (`MojoGrimoire.Interp.Eval`) destroys values as follows.
A value is destroyed where elaboration put a `drop` or a `withDrops`, when
an assignment replaces it, after its call for a temporary passed to a
borrowing parameter that elaboration does not name (`Expr.temp`), once
the values that the call's `withDrops` destroys early are destroyed, when a
call's result is not used, when `len` or `List[u](e)` has read a list
that is neither a place nor a returned reference, and when a function
returns, for every value it still owns. `p^.m(…)` with `var self` takes
the value out of `p`. Destroying a struct
runs its `__deinit__`, whose elaborated body destroys its fields, or else
destroys its fields in order, and a list its elements. A value that holds
nothing, a blank included, is skipped by conditional cleanup, which destroys only
the fields of a struct partly built (`dropPresent`); else such a struct is never
destroyed, since the checker rejects a program that would (R, D-0003). A
value taken out of a place leaves its blank there, and a variable declared
without a value starts as the blank of its type. A String has no
destructor with an observable effect. Writing a borrowed value as text
leaves it in place.

Calls nest no deeper than the run allows (#246). The interpreter runs a
Mojo call on the native stack of its own executable, and so would a
recursion deep enough overflow that stack and crash the executable: the
human ruled on 2026-11-30 to cap the depth of calls below that limit, so
that such a run stops with `outOfFuel`, a defined result. Each step of
evaluation that holds the native stack while the steps inside it run, a
function body, a statement, an expression, the arguments of a call or a
value being destroyed, takes levels for as long as it runs, more for a
step that holds more stack, so that the levels taken are those of the
steps under way, as the native stack holds frames for each. The machine
holds the levels left (`nested`), and a run that would need more stops.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- A variable of a function: the place it names, whether the function
owns its value and so destroys what is left of it when it returns, and its
type, which tells a place through the element of an `Int` (#127). -/
structure Binding where
  ref : Ref
  owned : Bool
  ty : Ty
  /-- An explicit `ref` binding writes through a live referent. -/
  alias : Bool := false
  /-- The convention of a parameter. An error that leaves the function
  destroys what a `deinit` or an `out` one still holds (`leaveRaised`). -/
  conv : Option Conv := none
  deriving DecidableEq, Repr

/-- The variables in scope, innermost first. -/
abbrev Env := List (Name × Binding)

/-- The ways a run stops before `main` returns. `stuck` is a state that a
program the checker accepts never reaches; it names what went wrong. -/
inductive RunError where
  | outOfFuel
  | indexOutOfBounds
  | negativePower
  /-- A program used an address where no value is, or no longer (#1903). The
  compiler gives such a program no defined result. -/
  | noValueAt (address : Nat) (what : String)
  | raised (message : String)
  /-- `exit(code)` (#1906). -/
  | exited (code : Int)
  | stuck (what : String)
  deriving DecidableEq, Repr

/-- What a call gives back: a value, a reference for a function with an
origin, or nothing. -/
inductive Result where
  | value (v : Value)
  | ref (r : Ref)

/-- A call's result with every integer literal in its value narrowed
(`Value.narrow`), as a value of its type. A reference is unchanged. -/
def Result.narrow : Result → Result
  | .value v => .value v.narrow
  | .ref r => .ref r

/-- A call catches its return, a loop catches its exits and a handler
catches a raised error, which carries its type (#1918). A machine failure or an operation found outside
the subset during evaluation stops the whole run. -/
inductive Signal where
  | error (e : RunError)
  | outside (what : String)
  | raised (error : Value) (type : Ty)
  | returned (r : Result)
  | exited (k : LoopExit)

/-- The signal of an `Error` of the library with the text `message`. -/
def raiseText (message : String) : Signal := .raised (.error message) builtinErrorType

/-- The machine: the store, the lines printed so far, and how many more
levels of the depth of calls are left (`nested`). -/
structure Machine where
  store : Array Value
  output : Array String
  depth : Nat
  /-- Structs whose live values may be discarded by raw storage operations. -/
  trivial : Thunk (List Name)
  /-- The call whose callee raised the error being unwound, if one did (#1593). -/
  raisedAt : Option Expr
  /-- What an error left to die after the parameters, in order (#1593). -/
  deferred : List Value
  /-- What surrounds the run; code that runs at compile time has nothing
  around it (#1907). -/
  system : Option System
  /-- Which address belongs to which place (#1903). -/
  book : AddressBook

/-- The evaluation of a part of the program. It can pause, so that other
threads run before it goes on (#2069). -/
abbrev EvalM := Pausing Signal Machine

/-- A step that uses the machine and cannot pause. An evaluation takes it as
it is (`Pausing.ofStep`). -/
abbrev StepM := ExceptT Signal (StateM Machine)

/-- Stops the run with the error `e`. -/
@[always_inline, inline] def fail {m : Type → Type} [MonadExceptOf Signal m] {α : Type}
    (e : RunError) : m α := throw (Signal.error e)

/-- Stops the run in a state that a checked program never reaches. -/
@[always_inline, inline] def stuck {m : Type → Type} [MonadExceptOf Signal m] {α : Type}
    (what : String) : m α := fail (.stuck what)

mutual
/-- Whether the place `p` reads the variable `x`, along its path or in an
index. -/
def placeReads (x : Name) : Place → Bool
  | .var y => y == x
  | .field p _ | .transferred p => placeReads x p
  | .index p i => placeReads x p || exprReads x i
  | .deref _ e => exprReads x e

/-- Whether the expression `e` reads the variable `x` anywhere: a place
of it, a receiver, or an index. -/
def exprReads (x : Name) : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false
  | .place p | .transfer p | .copy p => placeReads x p
  | .call _ args | .list _ args | .listInit _ args => args.any (exprReads x)
  | .method q _ args => placeReads x q || args.any (exprReads x)
  | .unary _ a | .temp _ a => exprReads x a
  | .binary _ a b => exprReads x a || exprReads x b
  | .withDrops a _ _ _ => exprReads x a
  | .callValue _ c args => exprReads x c || args.any (exprReads x)
end

/-- Whether the expression `e` reads one of the variables `xs`. -/
def readsAny (xs : List Name) (e : Expr) : Bool := xs.any fun x => exprReads x e

/-- Whether the expression `e` of a `ref` binding in an initializer may
read `self`: it reads `self`, or a reference already bound to it. Such a
binding aliases `self`, so a later use of it reads `self`. -/
def aliasesSelf (aliases : List Name) (e : Expr) : Bool :=
  exprReads "self" e || readsAny aliases e

/-- The aliases of `self` after the `ref` binding `x = e`, which adds `x`
when `e` may read `self`. -/
def withAlias (aliases : List Name) (x : Name) (e : Expr) : List Name :=
  if aliasesSelf aliases e then x :: aliases else aliases

/-- The statements that give `self` the value of the returned expression of
an initializer. When the expression reads `self`, directly or through a
reference bound to it, it is evaluated first, into a temporary, so that it
sees the old `self` as the compiler does; then the old `self`, if it holds
a value, dies, and the value becomes `self`. Otherwise the old `self` dies
first, as the pin records. -/
def initStore (reads : Bool) (e : Expr) : List Stmt :=
  if reads then
    [.decl "%init" .unknown (some e), .dropIfPresent (.var "self"),
     .assign (.var "self") (.transfer (.var "%init"))]
  else
    [.dropIfPresent (.var "self"), .assign (.var "self") e]

/-- The block `b` with each `return e` made the initialization of `self`
that it is (#437): `initStore` of whether `e` reads `self`, through the
`ref` bindings in scope `aliases` that alias it, then a bare `return`. -/
def initBody (aliases : List Name) : List Stmt → List Stmt
  | [] => []
  | .ret (some e) :: rest =>
    initStore (aliasesSelf aliases e) e ++ .ret none :: initBody aliases rest
  | .refDecl x e :: rest => .refDecl x e :: initBody (withAlias aliases x e) rest
  | .ifElse c a b :: rest =>
    .ifElse c (initBody aliases a) (initBody aliases b) :: initBody aliases rest
  | .whileLoop c body :: rest => .whileLoop c (initBody aliases body) :: initBody aliases rest
  | s :: rest => s :: initBody aliases rest

/-- The initializer `fd`, its body run by `initBody`: the checker accepts a
`return e` there only when it initializes the struct's type, so the
assignment stores it. -/
def initReturns (fd : FunDecl) : FunDecl := { fd with body := initBody [] fd.body }

/-- A new location holding `v`. The store is changed in place: no other
reference to the machine is held while it changes, so the array is not
copied, and a run that allocates `n` locations takes time linear in `n`. -/
def alloc (v : Value) : StepM Ref :=
  modifyGet fun m => (⟨m.store.size, []⟩, { m with store := m.store.push v })

/-- Keeps the type `t` of the location `loc` when it is that of a list or an
array, whose value does not tell which it is, nor of what (#1903). -/
def noteArray (loc : Nat) (t : Ty) : StepM Unit :=
  if t matches .array .. | .list _ then
    modify fun m => { m with book := { m.book with arrays := m.book.arrays.insert loc t } }
  else pure ()

/-- A new location holding `v`, a value of the type `t`. -/
def allocAs (t : Ty) (v : Value) : StepM Ref := do
  let r ← alloc v
  noteArray r.loc t
  pure r

/-- An old element reference can outlive a raw change of length.
The slot it names may now be beyond the initialized prefix. -/
def missingPart {α : Type} (r : Ref) : StepM α :=
  if r.path.any (· matches .elem _) then fail .indexOutOfBounds
  else stuck "no such part"

/-- The contents of the slot at `r`, including a blank. Initializing and
cleaning up a slot inspect it even when it holds no value. -/
def inspectRef (r : Ref) : StepM Value := do
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let some w := v.get r.path | missingPart r
  pure w

/-- Reading a value requires it to be initialized all the way down. -/
def readValue (v : Value) : StepM Value := do
  unless v.initialized do stuck "reading an uninitialized or destroyed value"
  pure v

/-- Whether `r` lies in memory with a number of places, such as that of
`alloc`, that is still there. A place in it may hold no value yet (#1822). -/
def inMemory (r : Ref) : StepM Bool := do
  let m ← get
  pure (m.book.arrays[r.loc]? matches some (.array ..) && m.store[r.loc]? matches some (.list ..))

/-- Stops the run when the location of `r` has an address: a pointer made of
that address has led to a value that is gone (#1903). Memory of the program's
own may hold no value yet, which stops it too. -/
def goneAt (r : Ref) : StepM Unit := do
  let book := (← get).book
  let elements (e : AddressEntry) : Bool := e.buffer && e.home.loc == r.loc
  if let some e := book.places[r.loc]?.bind (book.entries[·]?) <|> book.entries.find? elements then
    fail (.noValueAt e.start (if e.block then "no value yet" else "the value there is gone"))
  if ← inMemory r then throw (.outside "reading memory that holds no value")

/-- Reads the value reached by `r`. An operation on a list's storage,
such as locating an index, only needs the list itself to be present. -/
def readRef (r : Ref) (elements := true) : StepM Value := do
  let v ← inspectRef r
  if v matches .uninit && r.throughBytes then throw (.outside "reading bytes that no number has")
  if !elements && v matches .list .. then return v
  unless v.initialized do goneAt r
  readValue v

/-- Replaces the value at the reference `r` by `w`, in place, as `alloc`
does. -/
def writeRef (r : Ref) (w : Value) : StepM Unit := do
  if (← get).book.readOnly.contains r.loc then throw (.outside "a write to memory that is only to be read")
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let some v' := v.set r.path w | do
    if r.path.getLast? matches some (.listLength _) then fail .indexOutOfBounds
    else missingPart r
  modify fun m => { m with store := m.store.set! r.loc v' }

/-- Takes the value out of the reference `r`, and leaves what is left of
it, `Value.blank`, in its place. -/
def take (r : Ref) : StepM Value := do
  let v ← readRef r
  writeRef r v.blank
  pure v

/-- What a call of the function `fd` gives, from what its body returned and
the variables it started with: the value left in its `out` parameter, an
initializer's `self` included, which the body may have returned nothing
about, or else what it returned. The value moves out of the parameter, but for
`self`, which the construction takes. -/
def outResult (_prog : Program) (fd : FunDecl) (bound : Env) : Result → StepM Result
  | r => match fd.params.find? (·.conv == .out) with
    | some p => match bound.lookup p.name with
      | some b => do pure (.value (← if p.name == "self" then readRef b.ref else take b.ref))
      | none => pure r
    | none => pure r

/-- A call of a function with no `out` parameter gives what its body
returned. -/
theorem outResult_none {prog : Program} {fd : FunDecl} {bound : Env} {r : Result}
    (h : fd.params.find? (·.conv == .out) = none) : outResult prog fd bound r = pure r := by
  simp [outResult, h]

/-- Does an operation on what surrounds the run, and gives its result or its
error. Code that runs at compile time has no surroundings, and fails. -/
def askSystem {α : Type} (act : System → Answer (α × System)) : StepM (Except FileError α) := do
  let some s ← modifyGet fun m => (m.system, { m with system := none })
    | stuck "a use of what surrounds a run, at compile time"
  match act s with
  | .done (a, s) => modify fun m => { m with system := some s }; pure (.ok a)
  | .failed e => modify fun m => { m with system := some s }; pure (.error e)
  | .outside what => modify fun m => { m with system := some s }; throw (.outside what)

/-- `askSystem` for a function of C, which has the number of an error as that of
its last one (#2086). -/
def onSystem {α : Type} (act : System → Answer (α × System)) : StepM (Except FileError α) := do
  let r ← askSystem act
  if let .error e := r then
    modify fun m => { m with system := m.system.map fun s => { s with foreign := { s.foreign with error := e.number } } }
  pure r

/-- Runs `act` with `d` levels of the depth of calls taken, and gives them
back once it ends: stops the run with `outOfFuel` when fewer than `d` are
left. Each step of evaluation that holds the native stack while another
runs takes its levels this way, so the levels taken are those of the steps
under way. A `return` gives back the levels of its body's steps where the
body catches it (`runBody`). -/
@[inline] def nested {α : Type} (d : Nat) (act : EvalM α) : EvalM α := do
  let ok ← modifyGet fun m =>
    if m.depth < d then (false, m) else (true, { m with depth := m.depth - d })
  unless ok do fail .outOfFuel
  let r ← act
  modify fun m => { m with depth := m.depth + d }
  pure r

/-- Removes and destroys the value at `r`. Conditional cleanup, selected
by `ifPresent`, skips a slot that holds nothing. A partial value is
still passed to `destroy` to report the ownership error. -/
def destroyRef (r : Ref) (destroy : Value → EvalM Unit) (ifPresent := false) : EvalM Unit := do
  let v ← inspectRef r
  if (ifPresent || r.throughBytes) && v.empty then return
  writeRef r v.blank
  destroy v

/-- Prints the text `text`. -/
def emit (text : String) : StepM Unit :=
  modify fun m => { m with output := m.output.push text }

mutual
/-- The static type of the place `p` of the variables `env`, from the
types they are declared with, whatever their values hold: an index of an
`Int` is the `Int` (#127). -/
def placeTy (prog : Program) (env : Env) : Place → Option Ty
  | .var x => (env.lookup x).map (·.ty)
  | .field p f => (placeTy prog env p).bind fun t => (fieldOf prog t f).toOption
  | .index p _ => (placeTy prog env p).bind fun t => (indexedOf t).toOption
  | .transferred p => placeTy prog env p
  | .deref _ e => some (refTy prog env e)

/-- The static type of the reference that `e` names, for a `ref` binding:
a place, or a call of a function or a method that returns a reference. -/
def refTy (prog : Program) (env : Env) : Expr → Ty
  | .place p => (placeTy prog env p).getD .unknown
  | .call f _ => ((callSig prog f).toOption.map (·.result)).getD .unknown
  | .method p m args =>
    (((placeTy prog env p).bind fun t => (methodSig prog t m args.length).toOption).map
      (·.result)).getD .unknown
  | .withDrops e _ _ _ | .temp _ e => refTy prog env e
  | .transfer p | .copy p => (placeTy prog env p).getD .unknown
  | .list t _ => t
  | .callValue (.fn _ t _) _ _ => t
  | _ => .unknown
end

/-- A length alias carries the destruction rule for its element type.
Arrays and lists share a representation, so the value alone cannot
distinguish their rules. A struct's own `_len` stays an ordinary field. -/
def fieldStep (prog : Program) (env : Env) (p : Place) (f : Name) : StepM Step := do
  if f == "_len" then
    if let some (.list t) := placeTy prog env p then
      return .listLength (trivialType (← get).trivial.get t)
  pure (.field f)

/-- The position in a list of length `len` that the index `i` names. Mojo's
`List` does not count a negative index from the end: it is out of bounds. -/
def position (len : Nat) (i : Int) : StepM Nat :=
  if 0 ≤ i && i < len then pure i.toNat else fail .indexOutOfBounds

/-- What a variable of type `t` declared without a value holds: the blank
of a struct with fields, whose fields can then be assigned one by one, and
`uninit` for any other type, a trait among them, which no value has. -/
def blankOf (prog : Program) : Nat → Ty → StepM Value
  | 0, _ => fail .outOfFuel
  | n + 1, .struct s => do
    let some sd := dataStruct prog s |
      if Ty.struct s == errorTy prog || isTraitName prog s then pure .uninit
      else stuck s!"unknown struct {s}"
    if sd.fields.isEmpty then pure .uninit
    else pure (.struct s (← sd.fields.mapM fun (f, t) => do pure (f, ← blankOf prog n t)))
  | _ + 1, _ => pure .uninit

/-- The value of the struct `sd` with no field initialized, as `out self`
starts in `__init__`: each field is the blank of its type. -/
def emptyStruct (prog : Program) (fuel : Nat) (sd : StructDecl) : StepM Value := do
  pure (.struct sd.name (← sd.fields.mapM fun (f, t) => do pure (f, ← blankOf prog fuel t)))

/-- Every element lies between the bounds. When both fit, avoid
wrapping each element of the list. The fuel bounds the list's length,
as it bounds the depth of evaluation. Check it before building any part
of the list, even when the length is too large for any machine. -/
def rangeList (fuel : Nat) (r : IntRange) (k : IntKind := .int) : StepM Value := do
  let n := r.length
  if fuel < n then fail .outOfFuel
  pure (.packed (r.foldr k (fun x es => integerValue k x :: es) []))

end MojoGrimoire.Interp
