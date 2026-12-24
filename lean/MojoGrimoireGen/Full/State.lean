import MojoGrimoireGen.Full.Env

/-!
The variables in scope of the generator of programs over the whole subset
(#501), with their ownership state.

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

A view, `Span`, is a variable whose `roots` are the lists whose elements it
shows (#1225). A change of such a list itself ends the views of it, so it is
made only where every one of them is of the innermost loop (`changeable`), and
no later statement reads those before another value is assigned to them
(`endViews`).

Within one statement, `busy` holds the variables it has read so far and
`locked` those it has passed `mut`, transferred, or is assigning: a later
part of the statement may not read a locked variable, nor lock a busy one,
which keeps every call clear of `argumentExclusivity` and every assignment
clear of reading its own target (D-0012).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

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

/-- The context of a statement: the variables and the constants in scope, the
latest first, the loops around it, and what the statement has read and locked so far.
`raises` holds where an error has somewhere to go, a handler or the end of
a function that raises, `caught` in the body of a `try` with a handler, but
not in a loop there, `inFinally` in the block of a `finally`, and `chosen` in
that of a `comptime if`. `valued` holds in a function that takes values in
brackets.
`next?` holds where a `break` or a `continue` may stand: the statements
that go before a `continue`. `leaving` holds in a block that ends with a
`break`, and `breaks` are the variables where each `break` of the innermost
loop leaves it. `sums` holds in a function, which has the checksum's
accumulator, and in no method. -/
structure Ctx where
  vars : List Var := []
  consts : List Const := []
  depth : Nat := 0
  raises : Bool := false
  caught : Bool := false
  inFinally : Bool := false
  chosen : Bool := false
  valued : Bool := false
  next? : Option (List Stmt) := none
  leaving : Bool := false
  breaks : List (List Var) := []
  sums : Bool := true
  busy : List Name := []
  locked : List Name := []

/-- The generator's monad inside a function: `G` with the context. -/
abbrev GC := StateT Ctx G

/-- Lifts a generator into `GC`. -/
def lift {α : Type} (g : G α) : GC α := liftM g

/-- One of `xs` drawn uniformly, or `none` when it is empty. -/
def choose? {α : Type} (xs : List α) : GC (Option α) := do
  if xs.isEmpty then pure none else pure xs[← lift (below xs.length)]?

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
nothing refers to it, it is no loop's counter, it is not `kept`, and it is
no view. -/
def replaceable (v : Var) : Bool :=
  v.mutable && (!v.pinned || v.element) && !v.frozen && !v.counter && !v.kept && !isView v.ty

/-- Whether `t` has parts: a struct, a tuple or an `Optional`. -/
def hasParts (t : Ty) : Bool := t matches .struct _ || (elemTys? t).isSome || (heldTy? t).isSome

/-- Whether the end of a value of the type `t` may show: a struct, a tuple,
or a list or a dictionary of these. -/
def showsEnd (t : Ty) : Bool := hasParts t || match t with
  | .list u => hasParts u
  | t => (pairTys? t).any (hasParts ·.2)

/-- The places of the variable `v` of type `t`, at most two parts deep, a
field of a struct, an element of a tuple, the value of an `Optional` that
holds one on every path, or one of the first two elements
of a list of structs or tuples that has them on every path, with their
types. -/
def paths (env : Env) (v : Var) : List (Place × Ty) :=
  let base : Place := .var v.name
  let fieldsOf (p : Place) (t : Ty) : List (Place × Ty) := match t with
    | .struct s => ((env.struct? s).map fun si => si.fields.map fun (f, ft) => (.field p f, ft)).getD []
    | .list u | .listIter u (.view _) => if hasParts u then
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

/-- The views in scope of the elements of the list `x`. -/
def viewsOf (c : Ctx) (x : Name) : List Var :=
  c.vars.filter fun w => isView w.ty && w.init && w.roots.contains x

/-- Whether the statement may change what `v` stands for although views are in
scope: a new value for the element of a `for ref` loop ends the views of its
list, which the model does not always know (`fr_*` in `tests/sweep/views/`). -/
def unviewed (c : Ctx) (v : Var) : Bool := !v.element || v.roots.all fun x => (viewsOf c x).isEmpty

/-- Whether the statement may change the length of the list `v`, move it or
replace it: no view of it is from outside the innermost loop, where another
iteration could read it. -/
def changeable (c : Ctx) (v : Var) : Bool := (viewsOf c v.name).all (·.depth == c.depth)

/-- Ends the views of the list `x`, which the statement changes. -/
def endViews (x : Name) : GC Unit := modify fun c =>
  { c with vars := c.vars.map fun w =>
      if isView w.ty && w.roots.contains x then { w with init := false, moved := true, reset := true } else w }

/-- Whether the statement may change parts of the variable `v`: it may change,
and no reference points into it, nor, for a view, into its list. -/
def alterable (c : Ctx) (v : Var) : Bool :=
  v.mutable && !v.counter && !v.frozen && unviewed c v &&
    (!isView v.ty || v.roots.all fun x => (c.var? x).all (!·.frozen))

/-- The places of type `t` that the statement may pass `mut` or change:
their root may change, holds a value, and is neither busy nor locked. -/
def mutablePlaces (env : Env) (c : Ctx) (t : Ty) : List (Place × Var) :=
  (readablePlaces env c t).filter fun (_, v) => alterable c v && lockable c v &&
    (!isList t || changeable c v)

/-- The variables of type `t` that the statement may move: owned, not
pinned, not held in place, neither busy nor locked, and declared in the
innermost loop, or in the one around it when a `break` follows and the loop
has stored into no part of it. -/
def movable (c : Ctx) (t : Ty) : List Var :=
  c.vars.filter fun v => v.ty == t && v.init && v.mutable && !v.pinned && !v.stays && !v.counter &&
    (v.depth == c.depth || c.leaving && v.depth + 1 == c.depth && !v.stored) && lockable c v &&
    changeable c v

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
