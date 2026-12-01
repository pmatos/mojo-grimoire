import MojoGrimoire.Interp.Value
import MojoGrimoire.Check.Env

/-!
The machine that runs a program: a store of locations, the lines printed so
far, and the ways a run can stop early.

Every variable lives at a location of the store. A reference is a location
with a path to a part of its value, so that a `read`, `mut` or `ref`
argument and a `ref` binding name the very place they were given, and a
change through them is a change to that place. Locations are never reused.

`Int` is Mojo's 64-bit signed integer: arithmetic wraps around, `//` rounds
toward negative infinity and `%` takes the sign of the divisor, as in Mojo.
Both give 0 for a zero divisor, as Mojo's standard library defines them.
Two `Bool`s compare with `False` first, and two arrays or two lists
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
nothing, a blank included, needs nothing; a struct partly built is never
destroyed, since the checker rejects a program that would (R, D-0003). A
value taken out of a place leaves its blank there, and a variable declared
without a value starts as the blank of its type. A value that `print`
writes holds only `Int`s and `Bool`s, so it needs nothing.

Calls nest no deeper than the run allows (#246). The interpreter runs a
Mojo call on the native stack of its own executable, and so would a
recursion deep enough overflow that stack and crash the executable: the
human ruled on 2026-11-30 to cap the depth of calls below that limit, so
that such a run stops with `outOfFuel`, a defined result. The stack that a
body under way holds grows with how deeply the call it makes is nested in
its statements and expressions, and with how many arguments of a call
come before it, so each body counts as many levels as its syntax nests
above the deepest place where another body may begin (`bodyDepth`). Destroying a value holds the stack for each value it holds
in turn, so each of those counts one level too. The machine holds the
levels left (`nested`), and a run that would need more stops.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- A reference: a location, and the path to a part of its value. -/
structure Ref where
  loc : Nat
  path : List Step
  deriving DecidableEq, Repr

/-- A variable of a function: the place it names, whether the function
owns its value and so destroys what is left of it when it returns, and its
type, which tells a place through the element of an `Int` (#127). -/
structure Binding where
  ref : Ref
  owned : Bool
  ty : Ty
  deriving DecidableEq, Repr

/-- The variables in scope, innermost first. -/
abbrev Env := List (Name × Binding)

/-- The ways a run stops before `main` returns. `stuck` is a state that a
program the checker accepts never reaches; it names what went wrong. -/
inductive RunError where
  | outOfFuel
  | indexOutOfBounds
  | stuck (what : String)
  deriving DecidableEq, Repr

/-- What a call gives back: a value, a reference for a function with an
origin, or nothing. -/
inductive Result where
  | value (v : Value)
  | ref (r : Ref)

/-- Why evaluation stopped going forward: an error, or a `return` with its
result, which the call catches. -/
inductive Signal where
  | error (e : RunError)
  | returned (r : Result)

/-- The machine: the store, the lines printed so far, and how many more
levels of the depth of calls are left (`nested`). -/
structure Machine where
  store : Array Value
  output : Array String
  depth : Nat

/-- The monad of the interpreter. The machine survives an error, so that a
failed run still shows what it printed. -/
abbrev EvalM := ExceptT Signal (StateM Machine)

/-- Stops the run with the error `e`. -/
def fail {α : Type} (e : RunError) : EvalM α := throw (.error e)

/-- Stops the run in a state that a checked program never reaches. -/
def stuck {α : Type} (what : String) : EvalM α := fail (.stuck what)

/-- A new location holding `v`. The store is changed in place: no other
reference to the machine is held while it changes, so the array is not
copied, and a run that allocates `n` locations takes time linear in `n`. -/
def alloc (v : Value) : EvalM Ref :=
  modifyGet fun m => (⟨m.store.size, []⟩, { m with store := m.store.push v })

/-- The value at the reference `r`. -/
def readRef (r : Ref) : EvalM Value := do
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let some w := v.get r.path | stuck "no such part"
  pure w

/-- Replaces the value at the reference `r` by `w`, in place, as `alloc`
does. -/
def writeRef (r : Ref) (w : Value) : EvalM Unit := do
  let some v := (← get).store[r.loc]? | stuck "no such location"
  let some v' := v.set r.path w | stuck "no such part"
  modify fun m => { m with store := m.store.set! r.loc v' }

/-- Takes the value out of the reference `r`, and leaves what is left of
it, `Value.blank`, in its place. -/
def take (r : Ref) : EvalM Value := do
  let v ← readRef r
  writeRef r v.blank
  pure v

/-- The levels of a node above the deepest site below it, `c` levels deep
in its parts: one more, or none when no site lies below. -/
def above (c : Nat) : Nat := if c == 0 then 0 else c + 1

/-- Whether `e` is a scalar that a destroy needs nothing for: a literal, or
an operator on `Int`s or `Bool`s, which elaboration leaves as an operator
only then (struct operators become calls). -/
def scalarExpr : Expr → Bool
  | .int _ | .bool _ | .str _ | .unary .. => true
  | .binary op _ _ => op != .and && op != .or
  | _ => false

mutual
/-- How deep below the place `p` its deepest site lies (`exprSites`). -/
def placeSites : Place → Nat
  | .var _ => 0
  | .field p _ | .transferred p => above (placeSites p)
  | .index p i => above (max (placeSites p) (exprSites i))

/-- How many levels deep in `e` its deepest site lies, counting `e` as the
first, or 0 when it holds none. A site is where a function body or a
destroy may begin: a call, a method call, `and` and `or`, which may call
`__bool__` or destroy an operand, `List[u](e)`, and an expression that
destroys values once evaluated. `and` and `or` count two levels, since
evaluating one holds about twice the stack of another operation. -/
def exprSites : Expr → Nat
  | .place p | .transfer p | .copy p => above (placeSites p)
  | .call _ es => argsSites es + 1
  | .method p _ es => max (placeSites p) (argsSites es) + 1
  | .binary op a b =>
    let c := max (exprSites a) (exprSites b)
    if op == .and || op == .or then c + 2 else above c
  | .listInit _ es => exprsSites es + 1
  | .list _ es => above (exprsSites es)
  | .unary _ a | .temp _ a => above (exprSites a)
  | .withDrops e pre early post =>
    let c := max (exprSites e) (max (placesSites pre) (max (placesSites early) (placesSites post)))
    if pre.isEmpty && early.isEmpty && post.isEmpty then above c else c + 1
  | .int _ | .bool _ | .str _ => 0

/-- How deep the deepest site of the arguments `es` of a call lies: each
is evaluated one level deeper than the one before it, since the
interpreter holds a frame for each of those while it evaluates the next
(`evalArgs`). -/
def argsSites : List Expr → Nat
  | [] => 0
  | e :: es => max (exprSites e) (above (argsSites es))

/-- How deep the deepest site of the expressions `es` lies. -/
def exprsSites : List Expr → Nat
  | [] => 0
  | e :: es => max (exprSites e) (exprsSites es)

/-- How deep the deepest site of the places `ps` lies. -/
def placesSites : List Place → Nat
  | [] => 0
  | p :: ps => max (placeSites p) (placesSites ps)
end

mutual
/-- How deep the deepest site of the statement `s` lies. A statement that
destroys a value is a site itself: an assignment of a value that may hold
a struct, an expression statement, `_ = e`, `return` and `drop`. -/
def stmtSites : Stmt → Nat
  | .pass => 0
  | .decl _ _ e => above ((e.map exprSites).getD 0)
  | .refDecl _ e => above (exprSites e)
  | .print es => above (exprsSites es)
  | .assign p e =>
    let c := max (placeSites p) (exprSites e)
    if scalarExpr e then above c else c + 1
  | .expr e | .discard e | .ret (some e) => exprSites e + 1
  | .ret none => 1
  | .ifElse c a b => above (max (exprSites c) (max (stmtsSites a) (stmtsSites b)))
  | .whileLoop c b => above (max (exprSites c) (stmtsSites b))
  | .drop p => placeSites p + 1

/-- How deep the deepest site of the statements `ss` lies. -/
def stmtsSites : List Stmt → Nat
  | [] => 0
  | s :: ss => max (stmtSites s) (stmtsSites ss)
end

/-- The levels that a function body under way counts against the depth of
calls: one for the body, which destroys what it owns when it returns, and
one for each level its syntax nests above the deepest site where another
body or a destroy may begin (`exprSites`). Syntax nested deeper with no
site below holds the stack only while it is evaluated, and adds nothing
to a recursion. -/
def bodyDepth (body : List Stmt) : Nat := stmtsSites body + 1

/-- Runs `act` with `d` levels of the depth of calls taken, for a function
body (`bodyDepth`) or a value being destroyed, and gives them back once it
ends: stops the run with `outOfFuel` when fewer than `d` are left. -/
def nested {α : Type} (d : Nat) (act : EvalM α) : EvalM α := do
  let ok ← modifyGet fun m =>
    if m.depth < d then (false, m) else (true, { m with depth := m.depth - d })
  unless ok do fail .outOfFuel
  let r ← act
  modify fun m => { m with depth := m.depth + d }
  pure r

/-- Prints a line. -/
def emit (line : String) : EvalM Unit :=
  modify fun m => { m with output := m.output.push line }

/-- An integer wrapped to 64-bit two's complement. -/
def wrap (n : Int) : Int := (n + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

mutual
/-- The order of two values that an array or a list may hold and compare:
`Int`s by value, `Bool`s with `False` first, and arrays and lists
lexicographically, as the comparisons of `Array` and `List` order them
(#166, #185); `none` for any other pair. -/
def Value.order : Value → Value → Option Ordering
  | .int x, .int y => some (compare x y)
  | .bool x, .bool y => some (compare x.toNat y.toNat)
  | .list xs, .list ys => Value.orderList xs ys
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
two arrays or two lists, in their order (`Value.order`). `and` and `or`
are evaluated elsewhere, since they short-circuit. -/
def binary (op : BinOp) (a b : Value) : EvalM Value :=
  match op.arith, op, a, b with
  | some f, _, .int x, .int y => pure (.int (wrap (f x y)))
  | _, .lt, .int x, .int y => pure (.bool (decide (x < y)))
  | _, .le, .int x, .int y => pure (.bool (decide (x ≤ y)))
  | _, .gt, .int x, .int y => pure (.bool (decide (x > y)))
  | _, .ge, .int x, .int y => pure (.bool (decide (x ≥ y)))
  | _, .eq, .int x, .int y => pure (.bool (x == y))
  | _, .ne, .int x, .int y => pure (.bool (x != y))
  | _, op, a, b => match (Value.order a b).bind (ordered op) with
    | some r => pure (.bool r)
    | none => stuck "operands of the wrong type"

/-- The result of the unary operator `op`. -/
def unary (op : UnOp) (a : Value) : EvalM Value :=
  match op, a with
  | .neg, .int x => pure (.int (wrap (-x)))
  | .not, .bool x => pure (.bool (!x))
  | _, _ => stuck "operand of the wrong type"

/-- The static type of the place `p` of the variables `env`, from the
types they are declared with, whatever their values hold: an index of an
`Int` is the `Int` (#127). -/
def placeTy (prog : Program) (env : Env) : Place → Option Ty
  | .var x => (env.lookup x).map (·.ty)
  | .field p f => (placeTy prog env p).bind fun t => (fieldOf prog t f).toOption
  | .index p _ => (placeTy prog env p).bind fun
    | .list t | .array t _ => some t
    | .int => some .int
    | _ => none
  | .transferred p => placeTy prog env p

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

/-- The position in a list of length `len` that the index `i` names. Mojo's
`List` does not count a negative index from the end: it is out of bounds. -/
def position (len : Nat) (i : Int) : EvalM Nat :=
  if 0 ≤ i && i < len then pure i.toNat else fail .indexOutOfBounds

/-- What a variable of type `t` declared without a value holds: the blank
of a struct with fields, whose fields can then be assigned one by one, and
`uninit` for any other type. -/
def blankOf (prog : Program) : Nat → Ty → EvalM Value
  | 0, _ => fail .outOfFuel
  | n + 1, .struct s => do
    let some sd := findStruct prog s | stuck s!"unknown struct {s}"
    if sd.fields.isEmpty then pure .uninit
    else pure (.struct s (← sd.fields.mapM fun (f, t) => do pure (f, ← blankOf prog n t)))
  | _ + 1, _ => pure .uninit

/-- The value of the struct `sd` with no field initialized, as `out self`
starts in `__init__`: each field is the blank of its type. -/
def emptyStruct (prog : Program) (fuel : Nat) (sd : StructDecl) : EvalM Value := do
  pure (.struct sd.name (← sd.fields.mapM fun (f, t) => do pure (f, ← blankOf prog fuel t)))

/-- The number of elements of `range(start, stop, step)`: the `Int`s
`start + k * step`, from `k = 0` up, that come before `stop` in the
direction of `step`. A `step` of 0 gives none. They all lie between `start`
and `stop`, so none wraps around (#121). -/
def rangeLength (start stop step : Int) : Nat :=
  if 0 < step then ((stop - start + step - 1) / step).toNat
  else if step < 0 then ((start - stop - step - 1) / -step).toNat
  else 0

/-- The elements `start + k * step` of a range, for `k` from 0 below `n`,
put in front of `acc`. -/
def rangeElems (start step : Int) : Nat → List Value → List Value
  | 0, acc => acc
  | k + 1, acc => rangeElems start step k (.int (start + (k : Int) * step) :: acc)

/-- The list `range(start, stop, step)` built with the fuel `fuel`. The fuel
bounds the list's length, as it bounds the depth of evaluation: a range
with more elements than `fuel` runs out of it before the list is built, so
that no list too long for any machine is started. -/
def rangeList (fuel : Nat) (start stop step : Int) : EvalM Value := do
  let k := rangeLength start stop step
  if fuel < k then fail .outOfFuel
  pure (.list (rangeElems start step k []))

end MojoGrimoire.Interp
