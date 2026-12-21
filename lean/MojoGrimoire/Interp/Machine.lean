import MojoGrimoire.Core.Range
import MojoGrimoire.Interp.Value
import MojoGrimoire.Check.Cycles
import MojoGrimoire.Check.Places

/-!
The machine that runs a program: a store of locations, the lines printed so
far, and the ways a run can stop early.

Every variable lives at a location of the store. A reference is a location
with a path to a part of its value, so that a `read`, `mut` or `ref`
argument and a `ref` binding name the very place they were given, and a
change through them is a change to that place. Locations are never reused.

`Int` is Mojo's 64-bit signed integer: arithmetic on `Int`s wraps around,
`//` rounds toward negative infinity and `%` takes the sign of the divisor,
as in Mojo. Both give 0 for a zero divisor, as Mojo's standard library
defines them. An expression made only of integer literals stays at full
precision (`Value.intLit`) and narrows to 64 bits when it becomes an `Int`.
Two `Bool`s compare with `False` first. Strings, arrays and lists compare
lexicographically, element by element (#166, #185).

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
  deriving DecidableEq, Repr

/-- The variables in scope, innermost first. -/
abbrev Env := List (Name × Binding)

/-- The ways a run stops before `main` returns. `stuck` is a state that a
program the checker accepts never reaches; it names what went wrong. -/
inductive RunError where
  | outOfFuel
  | indexOutOfBounds
  | raised (message : String)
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
catches a raised error. A machine failure or an operation found outside
the subset during evaluation stops the whole run. -/
inductive Signal where
  | error (e : RunError)
  | outside (what : String)
  | raised (message : String)
  | returned (r : Result)
  | exited (k : LoopExit)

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

/-- The monad of the interpreter. The machine survives an error, so that a
failed run still shows what it printed. -/
abbrev EvalM := ExceptT Signal (StateM Machine)

/-- Stops the run with the error `e`. -/
def fail {α : Type} (e : RunError) : EvalM α := throw (.error e)

/-- Stops the run in a state that a checked program never reaches. -/
def stuck {α : Type} (what : String) : EvalM α := fail (.stuck what)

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
  | .int _ | .bool _ | .str _ | .funRef _ => false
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
def alloc (v : Value) : EvalM Ref :=
  modifyGet fun m => (⟨m.store.size, []⟩, { m with store := m.store.push v })

/-- An old element reference can outlive a raw change of length.
The slot it names may now be beyond the initialized prefix. -/
def missingPart {α : Type} (r : Ref) : EvalM α :=
  if r.path.any (· matches .elem _) then fail .indexOutOfBounds
  else stuck "no such part"

/-- The contents of the slot at `r`, including a blank. Initializing and
cleaning up a slot inspect it even when it holds no value. -/
def inspectRef (r : Ref) : EvalM Value := do
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let some w := v.get r.path | missingPart r
  pure w

/-- Reading a value requires it to be initialized all the way down. -/
def readValue (v : Value) : EvalM Value := do
  unless v.initialized do stuck "reading an uninitialized or destroyed value"
  pure v

/-- Reads the value reached by `r`. An operation on a list's storage,
such as locating an index, only needs the list itself to be present. -/
def readRef (r : Ref) (elements := true) : EvalM Value := do
  let v ← inspectRef r
  if !elements && v matches .list .. then return v
  readValue v

/-- What a call of the function `fd` gives, from what its body returned and
the variables it started with: the value left in its `out` parameter, an
initializer's `self` included, which the body may have returned nothing
about, or else what it returned. -/
def outResult (_prog : Program) (fd : FunDecl) (bound : Env) : Result → EvalM Result
  | r => match fd.params.find? (·.conv == .out) with
    | some p => match bound.lookup p.name with
      | some b => do pure (.value (← readRef b.ref))
      | none => pure r
    | none => pure r

/-- A call of a function with no `out` parameter gives what its body
returned. -/
theorem outResult_none {prog : Program} {fd : FunDecl} {bound : Env} {r : Result}
    (h : fd.params.find? (·.conv == .out) = none) : outResult prog fd bound r = pure r := by
  simp [outResult, h]

/-- Replaces the value at the reference `r` by `w`, in place, as `alloc`
does. -/
def writeRef (r : Ref) (w : Value) : EvalM Unit := do
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let some v' := v.set r.path w | do
    if r.path.getLast? matches some (.listLength _) then fail .indexOutOfBounds
    else missingPart r
  modify fun m => { m with store := m.store.set! r.loc v' }

/-- Takes the value out of the reference `r`, and leaves what is left of
it, `Value.blank`, in its place. -/
def take (r : Ref) : EvalM Value := do
  let v ← readRef r
  writeRef r v.blank
  pure v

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
  if ifPresent && v.empty then return
  writeRef r v.blank
  destroy v

/-- Prints a line. -/
def emit (line : String) : EvalM Unit :=
  modify fun m => { m with output := m.output.push line }

mutual
/-- The order of two values that an array or a list may hold and compare:
`Int`s by value, `Bool`s with `False` first, and Strings, arrays and lists
lexicographically, as the comparisons of `Array` and `List` order them
(#166, #185); `none` for any other pair. -/
def Value.order : Value → Value → Option Ordering
  | .int x, .int y => some (compare x y)
  | .bool x, .bool y => some (compare x.toNat y.toNat)
  | .string x, .string y => some (compare x y)
  | .list xs _, .list ys _ => Value.orderList xs ys
  | _, _ => Option.none

/-- The lexicographic order of two lists of values (`Value.order`). -/
def Value.orderList : List Value → List Value → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | x :: xs, y :: ys => match Value.order x y with
    | some .eq => Value.orderList xs ys
    | o => o
end

/-- Whether two values in the order `o` satisfy the comparison `op`;
`none` when `op` does not compare. -/
def ordered (op : BinOp) (o : Ordering) : Option Bool :=
  match op with
  | .lt => some (o == .lt)
  | .le => some (o != .gt)
  | .gt => some (o == .gt)
  | .ge => some (o != .lt)
  | .eq => some (o == .eq)
  | .ne => some (o != .eq)
  | _ => none

/-- The result of the arithmetic or comparison operator `op` on `Int`s, of
a comparison of two `Bool`s, `False` first (#185), or of a comparison of
two Strings, arrays or lists, in their order (`Value.order`). `and` and `or`
are evaluated elsewhere, since they short-circuit. -/
def binary (op : BinOp) (a b : Value) : EvalM Value :=
  match op.arith, op, a, b with
  | some f, _, .intLit x, .intLit y => pure (.intLit (f x y))
  | some f, _, _, _ => match a.toInt, b.toInt with
    | some x, some y => pure (.int (wrap (f x y)))
    | _, _ => stuck "operands of the wrong type"
  | _, op, .intLit x, .intLit y => match ordered op (compare x y) with
    | some r => pure (.bool r)
    | none => stuck "operands of the wrong type"
  | _, op, _, _ => match a.toInt, b.toInt with
    | some x, some y => match ordered op (compare x y) with
      | some r => pure (.bool r)
      | none => stuck "operands of the wrong type"
    | _, _ => match (Value.order a b).bind (ordered op) with
      | some r => pure (.bool r)
      | none => stuck "operands of the wrong type"

/-- The truth value of `v` that its `__bool__` gives, of the types whose
`__bool__` the model gives: a `Bool`, an `Int` that is not zero, or a
nonempty String or list (#187). -/
def truthOf : Value → Option Bool
  | .bool b => some b
  | .int x => some (x != 0)
  | .intLit x => some (x != 0)
  | .string text => some !text.isEmpty
  | .list es _ => some !es.isEmpty
  | _ => none

/-- The truth value of `v` (`truthOf`), which `and` and `or` test. -/
def asTruth (v : Value) : EvalM Bool :=
  match truthOf v with
  | some b => pure b
  | none => stuck "expected a Bool, an Int, a String or a list"

/-- The result of the unary operator `op`: `not` and `truth` test their
operand (`truthOf`). -/
def unary (op : UnOp) (a : Value) : EvalM Value :=
  match op, a with
  | .neg, .intLit x => pure (.intLit (-x))
  | .neg, .int x => pure (.int (wrap (-x)))
  | .not, a => do pure (.bool !(← asTruth a))
  | .truth, a => do pure (.bool (← asTruth a))
  | .invert, .int x => pure (.int (wrap (-(x + 1))))
  | .invert, .intLit x => pure (.intLit (-(x + 1)))
  | .invert, .bool b => pure (.bool (!b))
  | _, _ => stuck "operand of the wrong type"

/-- What `not` gives of what a struct's `__bool__` returns, whose
`__invert__` the compiler applies to that result (#420): `~` of an `Int`
is `-x - 1`, and the negation of a `Bool`. A struct's `__invert__` is a
call, which evaluation makes; any other result has no `__invert__`, and
the checker rejects it. -/
def invertedValue (v : Value) : EvalM Value := unary .invert v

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
  | .withDrops e _ _ _ => refTy prog env e
  | _ => .unknown
end

/-- A length alias carries the destruction rule for its element type.
Arrays and lists share a representation, so the value alone cannot
distinguish their rules. A struct's own `_len` stays an ordinary field. -/
def fieldStep (prog : Program) (env : Env) (p : Place) (f : Name) : EvalM Step := do
  if f == "_len" then
    if let some (.list t) := placeTy prog env p then
      return .listLength (trivialType (← get).trivial.get t)
  pure (.field f)

/-- The position in a list of length `len` that the index `i` names. Mojo's
`List` does not count a negative index from the end: it is out of bounds. -/
def position (len : Nat) (i : Int) : EvalM Nat :=
  if 0 ≤ i && i < len then pure i.toNat else fail .indexOutOfBounds

/-- What a variable of type `t` declared without a value holds: the blank
of a struct with fields, whose fields can then be assigned one by one, and
`uninit` for any other type, a trait among them, which no value has. -/
def blankOf (prog : Program) : Nat → Ty → EvalM Value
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
def emptyStruct (prog : Program) (fuel : Nat) (sd : StructDecl) : EvalM Value := do
  pure (.struct sd.name (← sd.fields.mapM fun (f, t) => do pure (f, ← blankOf prog fuel t)))

/-- Every element lies between the bounds. When both fit, avoid
wrapping each element of the list. The fuel bounds the list's length,
as it bounds the depth of evaluation. Check it before building any part
of the list, even when the length is too large for any machine. -/
def rangeList (fuel : Nat) (r : IntRange) : EvalM Value := do
  let n := r.length
  if fuel < n then fail .outOfFuel
  pure (.list (r.foldr .int (fun x es => Value.int x :: es) []) n)

end MojoGrimoire.Interp
