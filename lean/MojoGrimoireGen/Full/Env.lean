import MojoGrimoireGen.Basic
import MojoGrimoire.Core.Tuple

/-!
The context of the generator of programs over the whole subset (#501): the
structs and functions declared so far, the variables in scope with their
ownership state, and the swarm configuration that a program draws.

A variable's state is what `MojoGrimoire.Check.State` tracks for it, in the
terms a generator needs to pick only valid productions:

- `init`: it holds a value on every path; a transfer `x^` clears it, and
  an assignment sets it;
- `mutable`: it may be changed: a local, or a `mut` or `var` parameter;
- `pinned`: it is a parameter that the caller still owns, or a reference,
  or the target of a reference, so it is never moved nor replaced whole;
- `frozen`: a reference points into it, so it is only read: never passed
  `mut` or `ref`, appended to, nor assigned in part, which could
  invalidate the reference;
- `depth`: the number of loops around its declaration: only a variable
  declared in the innermost loop may be moved there, or a later iteration
  would read it after the move;
- `minLen`: for a list, a length it has at least on every path, so
  that a constant index below it is in bounds; for an `Optional`, 1 when it
  holds a value on every path;
- `stored`: the innermost loop so far stores into a part of it;
- `moved`, `reset`: the innermost `try` body so far moves its value out,
  or gives it another, so that a handler, which may run after any step of
  the body, cannot count on the value from before;
- `kept`: no assignment replaces it whole here, and `stays`: no expression
  moves it here (`tryStmt`);
- `roots`: for a reference, the variables that it refers into, so that
  no call takes the one `mut` and the other by reference;
- `element`: it is a reference to an element of a list, which an assignment
  to it replaces.

Within one statement, `busy` holds the variables it has read so far and
`locked` those it has passed `mut`, transferred, or is assigning: a later
part of the statement may not read a locked variable, nor lock a busy one,
which keeps every call clear of `argumentExclusivity` and every assignment
clear of reading its own target (D-0012).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The constructs a program may use: each program draws some, as in swarm
testing (Groce et al., ISSTA 2012), which finds more than allowing all. -/
structure Features where
  structs : Bool := true
  deinits : Bool := true
  methods : Bool := true
  lists : Bool := true
  calls : Bool := true
  refs : Bool := true
  transfers : Bool := true
  loops : Bool := true
  /-- Whether some loops are `for` loops, whether loops hold `break` and
  `continue`, and whether lists hold structs and tuples. -/
  fors : Bool := false
  exits : Bool := false
  owners : Bool := false
  /-- The number types that the program uses besides `Int`. -/
  numbers : List NumTy := []
  strings : Bool := false
  tuples : Bool := false
  optionals : Bool := false
  conditionals : Bool := false
  raising : Bool := false
  traits : Bool := false
  keywords : Bool := false
  deriving Repr

/-- What a method of a trait does with its receiver: reads it, changes it,
or has none, when it is static. -/
inductive Receiver where
  | read
  | mutable
  | static
  deriving BEq, Repr

/-- A method of a trait: its name, what it does with its receiver, the
type of its one other parameter, `d`, its result, whether it may raise,
and whether the trait gives it a body. -/
structure MInfo where
  name : Name
  receiver : Receiver
  arg : Ty
  result : Ty
  raises : Bool
  default : Bool

/-- A trait the program declares: its name, its methods, the inherited ones
first, and the traits that a type which conforms to it meets, itself
among them. -/
structure TInfo where
  name : Name
  methods : List MInfo
  met : List Name

/-- What a type parameter's bound gives: a trait of the program, how its
values are copied, whether `print` writes them, and whether they may be
moved and destroyed, `owned`. -/
structure Bound where
  trait : Option Name
  copying : Copying
  writable : Bool
  owned : Bool

/-- A struct the program declares: its fields, how it is copied, whether it
is `@fieldwise_init` (otherwise it declares `__init__`), whether it has a
`__deinit__`, its getters `g(self) -> T`, and its setters
`s(mut self, d: T)`, each with the field of the number type `T` that it
adds `d` to. `checks` and `puts` are the getters and setters that may
raise. `methods` are the methods it has from the trait it conforms to,
those that `impls` declares and those that are the trait's defaults,
`traits` the traits of the program that it meets, and `conformances` the
traits it names beside that of its `copying`. An `archetype` stands for a
type parameter in a body, or for a trait in its defaults, and has no
fields; one that is not `owned` is neither moved nor destroyed. -/
structure SInfo where
  name : Name
  fields : List (Name × Ty)
  copying : Copying
  fieldwise : Bool
  deinit : Bool
  getters : List (Name × Name × Ty) := []
  setters : List (Name × Name × Ty) := []
  checks : List (Name × Name × Ty) := []
  puts : List (Name × Name × Ty) := []
  methods : List MInfo := []
  impls : List FunDecl := []
  traits : List Name := []
  conformances : List Name := []
  writable : Bool := false
  owned : Bool := true
  archetype : Bool := false

/-- A function the program declares: its name, parameters, result and
origin, and whether it is declared `raises`. A generic one has a bound for
each type parameter, which the parameters and the result name as a struct;
`typeArgs` are the structs for them in an instance (`Env.instances`). -/
structure FInfo where
  name : Name
  params : List Param
  result : Ty
  origin : Option (List Name) := none
  raises : Bool := false
  bounds : List (Name × Bound) := []
  typeArgs : List Name := []

/-- What the declarations so far give: the structs, the functions that a
later function may call, the tuple types and the types of optional values
that the program uses, the structs
and tuples that its lists may hold beside numbers, its traits, and its
features. -/
structure Env where
  structs : List SInfo := []
  tuples : List Ty := []
  optionals : List Ty := []
  elems : List Ty := []
  funs : List FInfo := []
  traits : List TInfo := []
  features : Features := {}

/-- More than how deep the types of the program nest: a struct may hold a
tuple of scalars and structs declared before it, and a tuple holds structs. -/
def Env.fuel (env : Env) : Nat := 2 * env.structs.length + 3

/-- The struct of the name `s`. -/
def Env.struct? (env : Env) (s : Name) : Option SInfo := env.structs.find? (·.name == s)

/-- The types whose values are folded into the checksum and printed: `Int`,
`Bool`, and the other number types and `String` as the program uses them. -/
def Env.scalars (env : Env) : List Ty :=
  [.int, .bool] ++ env.features.numbers.map .num ++ if env.features.strings then [.string, .string] else []

/-- Whether `t` is a number type, `Bool` or `String`. -/
def isScalar (t : Ty) : Bool := t.isNum || t == .bool || t == .string

/-- Whether `t` is a list type. -/
def isList : Ty → Bool
  | .list _ => true
  | _ => false

/-- The type `Tuple[t₁, …]` as the parser reads it. -/
def tupleTy (ts : List Ty) : Ty := appliedTy "Tuple" ts

/-- The types of the elements of `t`, if it is a tuple type. -/
def elemTys? : Ty → Option (List Ty)
  | .fn ps r _ => if appliedGeneric? r == some "Tuple" then some ps.types else none
  | _ => none

/-- The type `Optional[t]` as the parser reads it. -/
def optionalTy (t : Ty) : Ty := appliedTy "Optional" [t]

/-- The type of the value that a `t` may hold, if it is an `Optional`. -/
def heldTy? : Ty → Option Ty
  | .fn ps r _ => if appliedGeneric? r == some "Optional" then ps.types.head? else none
  | _ => none

/-- Whether `print` writes a value of the type `t`: a scalar, a tuple of
scalars, or an `Optional` of one of these. -/
def printable (t : Ty) : Bool :=
  let whole (t : Ty) := isScalar t || (elemTys? t).any (·.all isScalar)
  whole ((heldTy? t).getD t)

/-- The more restrictive of two ways of copying. -/
def meetCopying : Copying → Copying → Copying
  | .none, _ | _, .none => .none
  | .explicit, _ | _, .explicit => .explicit
  | .implicit, .implicit => .implicit

/-- How a value of the type `t`, which holds no other, is copied: a
number, a `Bool` and a `String` implicitly, a struct as it declares. -/
def Env.ownCopying (env : Env) : Ty → Copying
  | .num _ | .bool | .string => .implicit
  | .struct s => ((env.struct? s).map (·.copying)).getD .none
  | _ => .none

/-- How a value of the type `t`, which is no tuple and no list, is copied: an
`Optional` as the value, or the elements of the tuple, that it holds. -/
def Env.partCopying (env : Env) (t : Ty) : Copying :=
  let u := (heldTy? t).getD t
  (((elemTys? u).getD [u]).map env.ownCopying).foldl meetCopying .implicit

/-- How a value of the type `t` is copied: a tuple as the least free of its
elements, a list explicitly when its elements can be copied. -/
def Env.copying (env : Env) (t : Ty) : Copying :=
  let whole (t : Ty) := match elemTys? t with
    | some ts => (ts.map env.partCopying).foldl meetCopying .implicit
    | none => env.partCopying t
  match t with
  | .list u => meetCopying .explicit (whole u)
  | t => whole t

/-- Whether `t` is a type parameter, or a trait in its defaults. -/
def Env.isArchetype (env : Env) : Ty → Bool
  | .struct s => (env.struct? s).any (·.archetype)
  | _ => false

/-- Whether the struct or type parameter `si` meets the bound `b`. -/
def SInfo.meets (si : SInfo) (b : Bound) : Bool :=
  b.trait.all si.traits.contains && meetCopying b.copying si.copying == b.copying &&
    (!b.writable || si.writable) && (!b.owned || si.owned)

/-- The function `fi` for each choice of structs, or type parameters in
scope, that meet its bounds; itself alone when it is not generic. -/
def Env.instances (env : Env) (fi : FInfo) : List FInfo :=
  let choices := fi.bounds.foldl (init := [[]]) fun cs (_, b) => cs.flatMap fun c =>
    (env.structs.filter (·.meets b)).map fun si => c ++ [si.name]
  choices.map fun typeArgs =>
    -- All at once, since the function it stands in may name its own alike.
    let put (t : Ty) : Ty := match ((fi.bounds.map (·.1)).zip typeArgs).find? (t == .struct ·.1) with
      | some (_, s) => .struct s
      | none => t
    { fi with params := fi.params.map fun p => { p with ty := put p.ty }, result := put fi.result, typeArgs }

/-- A variable in scope and its ownership state. -/
structure Var where
  name : Name
  ty : Ty
  init : Bool := true
  mutable : Bool := true
  pinned : Bool := false
  frozen : Bool := false
  counter : Bool := false
  depth : Nat := 0
  minLen : Nat := 0
  stored : Bool := false
  moved : Bool := false
  reset : Bool := false
  kept : Bool := false
  stays : Bool := false
  roots : List Name := []
  element : Bool := false
  deriving Repr

/-- The context of a statement: the variables in scope, the latest first,
the loops around it, and what the statement has read and locked so far.
`raises` holds where an error has somewhere to go, a handler or the end of
a function that raises, `caught` in the body of a `try` with a handler, but
not in a loop there, and `inFinally` in the block of a `finally`.
`next?` holds where a `break` or a `continue` may stand: the statements
that go before a `continue`. `leaving` holds in a block that ends with a
`break`, and `breaks` are the variables where each `break` of the innermost
loop leaves it. `sums` holds in a function, which has the checksum's
accumulator, and in no method. -/
structure Ctx where
  vars : List Var := []
  depth : Nat := 0
  raises : Bool := false
  caught : Bool := false
  inFinally : Bool := false
  next? : Option (List Stmt) := none
  leaving : Bool := false
  breaks : List (List Var) := []
  sums : Bool := true
  busy : List Name := []
  locked : List Name := []

/-- The generator's monad inside a function: `G` with the context. -/
abbrev GC := StateT Ctx G

/-- The variable named `x`. -/
def Ctx.var? (ctx : Ctx) (x : Name) : Option Var := ctx.vars.find? (·.name == x)

/-- `ctx` with the variable `x` changed by `f`. -/
def Ctx.update (ctx : Ctx) (x : Name) (f : Var → Var) : Ctx :=
  { ctx with vars := ctx.vars.map fun v => if v.name == x then f v else v }

/-- Changes the variable `x` by `f`. -/
def modifyVar (x : Name) (f : Var → Var) : GC Unit := modify (·.update x f)

/-- Declares the variable `v`. -/
def declare (v : Var) : GC Unit := modify fun c => { c with vars := v :: c.vars }

/-- Whether the statement may read the variable `x`: it holds a value and
is not locked, nor is what it refers into. -/
def readable (c : Ctx) (v : Var) : Bool := v.init && (v.name :: v.roots).all (!c.locked.contains ·)

/-- Whether the statement may lock the variable `v`: it is neither busy
nor locked. -/
def lockable (c : Ctx) (v : Var) : Bool := !c.busy.contains v.name && !c.locked.contains v.name

/-- Whether a call may take the variable `v` by reference: neither it nor
what it refers into is busy or locked. -/
def passable (c : Ctx) (v : Var) : Bool :=
  (v.name :: v.roots).all fun x => !c.busy.contains x && !c.locked.contains x

/-- Whether the variable `v` is from outside the loop that the statement
stands in. -/
def outside (c : Ctx) (v : Var) : Bool := v.depth < c.depth || !v.roots.isEmpty && c.depth > 0

/-- Records that the statement reads `x`. -/
def markBusy (x : Name) : GC Unit := modify fun c => { c with busy := x :: c.busy }

/-- Records that the statement locks `x`. -/
def markLocked (x : Name) : GC Unit := modify fun c => { c with locked := x :: c.locked }

/-- Records that a call takes the variable `v` by reference: locks it, and
what it refers into. -/
def markPassed (v : Var) : GC Unit :=
  modify fun c => { c with locked := v.name :: v.roots ++ c.locked }

/-- Starts a new statement: nothing read or locked yet. -/
def newStatement : GC Unit := modify fun c => { c with busy := [], locked := [] }

/-- The value `p.value()` of the optional place `p`. -/
def valueOf (p : Place) : Place := .deref "" (.method p "value" [])

/-- The root variable of a place, also of the value of an `Optional`. -/
def Place.root : Place → Name
  | .deref _ (.method p "value" _) => Place.root p
  | .var x | .deref x _ => x
  | .field p _ | .index p _ | .transferred p => Place.root p

/-- Whether an assignment may replace the variable `v` whole: it may change,
nothing refers to it, it is no loop's counter, and it is not `kept`. -/
def replaceable (v : Var) : Bool :=
  v.mutable && (!v.pinned || v.element) && !v.frozen && !v.counter && !v.kept

/-- Whether `t` has parts: a struct, a tuple or an `Optional`. -/
def hasParts (t : Ty) : Bool := t matches .struct _ || (elemTys? t).isSome || (heldTy? t).isSome

/-- Whether the end of a value of the type `t` may show: a struct, a tuple,
or a list of these. -/
def showsEnd (t : Ty) : Bool := hasParts t || match t with
  | .list u => hasParts u
  | _ => false

/-- The places of the variable `v` of type `t`, at most two parts deep, a
field of a struct, an element of a tuple, the value of an `Optional` that
holds one on every path, or one of the first two elements
of a list of structs or tuples that has them on every path, with their
types. -/
def paths (env : Env) (v : Var) : List (Place × Ty) :=
  let base : Place := .var v.name
  let fieldsOf (p : Place) (t : Ty) : List (Place × Ty) := match t with
    | .struct s => ((env.struct? s).map fun si => si.fields.map fun (f, ft) => (.field p f, ft)).getD []
    | .list u => if hasParts u then
        (List.range (min v.minLen 2)).map fun k => (.index p (.int (k : Nat)), u) else []
    | t => ((elemTys? t).getD []).zipIdx.map fun (et, k) => (.index p (.int k), et)
  let one := match heldTy? v.ty with
    | some u => if v.minLen > 0 then [(valueOf base, u)] else []
    | none => fieldsOf base v.ty
  (base, v.ty) :: one ++ one.flatMap fun (p, t) => fieldsOf p t

/-- The places of type `t` that the statement may read, with whether their
root may change. -/
def readablePlaces (env : Env) (c : Ctx) (t : Ty) : List (Place × Var) :=
  c.vars.flatMap fun v =>
    if readable c v then (paths env v).filterMap fun (p, pt) => if pt == t then some (p, v) else none
    else []

/-- The places of type `t` that the statement may pass `mut` or change:
their root may change, holds a value, and is neither busy nor locked. -/
def mutablePlaces (env : Env) (c : Ctx) (t : Ty) : List (Place × Var) :=
  (readablePlaces env c t).filter fun (_, v) => v.mutable && !v.counter && !v.frozen && lockable c v

/-- The variables of type `t` that the statement may move: owned, not
pinned, not held in place, neither busy nor locked, and declared in the
innermost loop, or in the one around it when a `break` follows and the loop
has stored into no part of it. -/
def movable (c : Ctx) (t : Ty) : List Var :=
  c.vars.filter fun v => v.ty == t && v.init && v.mutable && !v.pinned && !v.stays && !v.counter &&
    (v.depth == c.depth || c.leaving && v.depth + 1 == c.depth && !v.stored) && lockable c v

/-- Whether the loop has moved `v`, a variable from outside it, before a
`break`: it is stored into no more, since after the loop no `print` can
read it (D-0018). -/
def gone (c : Ctx) (v : Var) : Bool := v.moved && v.depth < c.depth

/-- The variables of `outer` with the state each has after a block whose
context ends as `inner`: the block's own variables go out of scope. What
a reference in the block pinned or froze stays so, which is more than the
language asks, but never less. -/
def restrict (outer inner : List Var) : List Var :=
  outer.map fun v => match inner.find? (·.name == v.name) with
    | some w =>
      let pinned := v.pinned || w.pinned
      let frozen := v.frozen || w.frozen
      let (stored, moved, reset) := (v.stored || w.stored, v.moved || w.moved, v.reset || w.reset)
      { v with init := w.init, minLen := w.minLen, pinned, frozen, stored, moved, reset }
    | none => v

/-- The variables of `outer` after an `if` whose blocks end as `yes` and
`no`: one holds a value when both blocks leave it one, and a list has the
shorter of the two lengths. -/
def join (outer yes no : List Var) : List Var :=
  let y := restrict outer yes
  let n := restrict outer no
  (y.zip n).map fun (a, b) =>
    let (init, stored) := (a.init && b.init, a.stored || b.stored)
    let (moved, reset) := (a.moved || b.moved, a.reset || b.reset)
    let (pinned, frozen) := (a.pinned || b.pinned, a.frozen || b.frozen)
    { a with init, stored, moved, reset, pinned, frozen, minLen := min a.minLen b.minLen }

end MojoGrimoireGen.Full
