import MojoGrimoire.Check.Phase
import MojoGrimoire.Core.Way

/-!
What the checker knows at each point of a function body: the variables in
scope, how the function holds each one, and which parts of each are
initialized.

A part of a variable is a path of field names from the variable: the empty
path is the whole variable, and `[f, g]` is its field `f.g`. The state of a
variable is the list of its uninitialized parts. An initialized variable has
none, and one that is declared without a value, or whose value was
transferred, has the whole variable, the empty path. Moving a field out adds
that field's path. A part is initialized when no uninitialized part is
above or below it. The elements of a list or an array are not parts: they
are initialized whenever the list or array is, and so is the element of an
`Int`, the `Int` itself (#127).

A variable also records the fields moved out of it with `^` that it has not
been given again. The compiler cannot destroy a struct with such a field
missing, nor overwrite it, so while the variable still holds a part, or
when the field was moved out of a part held whole, the variable may not
end, and no part above such a field may be assigned, until that same field
is assigned again.
Assigning its sub-fields one by one does not count: until then, the field
and the parts above it may not be read whole. A variable moved out whole is
recorded as moved too, at the empty path.

Mojo builds a struct field by field when its fields are assigned while it
is uninitialized, and treats it otherwise than one initialized whole (#51).
The state records three more lists of parts for it. The parts that may
hold a value, on some path through the function, are what destroying the
variable destroys: a variable that holds nothing may end even with fields
moved out, since nothing of it is destroyed. The touched parts are those
held whole whose inside changed, by a part of them moved out or assigned,
and fields moved out of such owners. This remembers which moves require
replacement even when a different branch moves the owner whole.
The pieces are the parts built from their fields, which Mojo never counts
as initialized whole, even once every field is assigned, so they may not
be read whole. The `self` of `__init__` is the exception: once its fields
are all assigned, it is whole, unless it was moved out whole before.

A reference into an element of a list is invalidated when the list, or a
place that holds it, is changed as a whole: assigned, or passed `mut`,
which includes the list methods `append` and `pop`. Changing one element
of a list does not invalidate it, and an array's elements are not
invalidated by changes to the array, since an array holds them in place.
Passing a place `ref` or `read`, or subscripting it, changes nothing. The
state records the references bound with `ref` that are invalidated, and
the changes made so far in the current statement, so that an operand
located before a later operand changes its list is found too.

The checker checks a program in three phases, which report the compiler's
tiers of errors (`Phase`): the type phase skips the checks of the later
phases, uses of what is uninitialized and of invalidated references among
them, so that in it every variable is whole.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A step from a place down to a part of it, with indices left out: a
field, an element of a list, an element of an array, or the element of an
`Int`, which is no location of its own (#127). `part r` is the part of an
origin that the reference `r`, which a call returned, points to: a path of
fields and elements of arrays that the callee chose and its signature does
not name, possibly empty (#1404, #1589). -/
inductive ShapeStep where
  | field (f : Name)
  | listElem
  | arrayElem
  | intElem
  | part (r : Name)
  deriving BEq

/-- What a place names with its indices left out: the variable it starts
from, and the steps down from it. -/
abbrev Shape := Name × List ShapeStep

/-- How a function holds a variable. `owned` is a local variable or a `var`
parameter; `constructing` the `self` of `__init__`, which starts
uninitialized and must be initialized when the function returns; `mutable` a
`mut` parameter; `iteration` the variable of a `for`, which may change only
through a local reference; `readOnly` a `read` parameter; `refParam` a `ref`
parameter, which may not be changed either; and `dying` the
`self` of `__deinit__`, which owns its value and may leave fields moved out.
`alias os ss m t` is a reference bound with `ref`: it points into the
places `os`, whose shapes, with the parts it points to, are `ss`, may be
changed when `m` holds, and may point into a temporary, which `os` leaves
out, when `t` holds (#80). -/
inductive Access where
  | owned
  | constructing
  | mutable
  | iteration
  /-- An owned array of borrowed iterators carries their list origins. -/
  | iteratorArray (origins : List Place)
  | readOnly
  | refParam
  | dying
  | alias (origins : List Place) (shapes : List Shape) (mutable : Bool) (temporary : Bool)
  deriving BEq

/-- A path of field names, from a variable to one of its parts. -/
abbrev Path := List Name

/-- A variable in scope: its name, type, how it is held, its
uninitialized parts, the parts moved out of it that it has not been given
again, the parts that may hold a value, the touched parts, and the pieces,
the parts built from their fields. -/
structure VarState where
  name : Name
  ty : Ty
  access : Access
  uninit : List Path
  moved : List Path
  held : List Path
  touched : List Path
  pieces : List Path
  deriving BEq

/-- Changes to locations in the current statement, most recent first.
Saving a mark and extending the log cost constant time. The length
invariant makes a suffix from a mark available without walking past
the changes that precede it (#305). -/
structure ChangeLog where
  length : Nat
  newest : List Shape
  count : newest.length = length

instance : BEq ChangeLog := ⟨fun a b => a.newest == b.newest⟩

def ChangeLog.empty : ChangeLog := ⟨0, [], rfl⟩

def ChangeLog.push (c : ChangeLog) (m : Shape) : ChangeLog :=
  ⟨c.length + 1, m :: c.newest, by simp [c.count]⟩

/-- The suffix since mark `k`, in the order the changes occurred. -/
def ChangeLog.drop (c : ChangeLog) (k : Nat) : List Shape :=
  (c.newest.take (c.length - k)).reverse

theorem ChangeLog.drop_eq (c : ChangeLog) (k : Nat) :
    c.drop k = c.newest.reverse.drop k := by
  simp [drop, List.drop_reverse, c.count]

@[simp] theorem ChangeLog.drop_length (c : ChangeLog) : c.drop c.length = [] := by
  simp [drop]

/-- What a `break`, a `continue` or the failure of a case leaves for the
point it goes to: the variables in scope outside the body it leaves, and the references that are
invalidated (`State`). -/
abbrev LoopEdge := List VarState × List Name

/-- What leaves the body of a `try` or a `finally` so far: how many
variables are in scope outside it, what its error edges leave, joined for each
type of error (#1918), whether an error leaves it from a handler that none
reaches (`phantom`), and what the `return` statements leave that its cleanup
runs for, if it is a `finally` (`cleanup`, #1460). It `raises` when an error of
the cleanup leaves the function. The body of a `with` is `optional`, and `ends`
is what its other ways out leave (`checkEnds`). -/
structure Clause where
  depth : Nat
  cleanup : Bool
  raised : List (Ty × LoopEdge) := []
  phantom : Bool := false
  raises : Bool := false
  returned : Option LoopEdge := none
  optional : Bool := false
  ends : Option LoopEdge := none
  deriving BEq

/-- The checker's state: the variables in scope, innermost first, whether
the current point can be reached, the references bound with `ref` that are
invalidated, and the places changed as a whole so far in the current
statement, in order, the phase and the stage of the flow phase, whether implicit
copies are checked (`copyChecks`, cleared only while a value or a call's
arguments are matched again before their copies, `copyLast`), whether a
temporary origin argument is rejected (`strictOrigins`), whether the test
of an `Int` or a list is rejected, in a program where a constant test
makes code dead (`folds`, #346), whether the literal being checked
initializes a value where it stands, so that it builds each literal among
its elements in its turn (`standing`, #1397), whether the operand being
checked is one of an operation that runs its late getters once all its
operands are evaluated (`slotted`), the changes of such getters that wait
for their operations (`deferred`), innermost last, and where those of the
operation being checked start (`slotFrom`), what the
instantiation phase records (`InstEvent`), and the structs that the
declarations resolve in their order (`resolved`, `resolvedInOrder`), which
the body never changes (#880). Inside a loop's body, `loop`
holds how many variables are in scope outside it, and `breaks` and
`continues` what its `break` and `continue` statements leave so far,
joined (#276). `next` and `failures` do the same for a case of a `match`
and the jumps from it to the cases after it (#1810). `tries` holds what leaves the body of each `try` and
`finally` around the point, innermost first (`Clause`), `raising` marks an
operation whose edge has not left yet (#1593), with an error of the type
`errorKind`, `caught` holds the edges that reach the innermost handler (#1918),
`phantom` holds in a handler that no error reaches, and `path` is the way for
which a cleanup is checked, `none` for the normal end (#1460). -/
structure State where
  vars : List VarState
  live : Bool
  stale : List Name
  changes : ChangeLog
  phase : Phase := .flow
  stage : Stage := .ends
  copyChecks : Bool := true
  strictOrigins : Bool := false
  folds : Bool := false
  standing : Bool := false
  slotted : Bool := false
  deferred : Array (List Place) := #[]
  slotFrom : Nat := 0
  events : List InstEvent := []
  resolved : List Name
  raises : Bool := false
  handling : Bool := false
  loop : Option Nat := none
  breaks : Option LoopEdge := none
  continues : Option LoopEdge := none
  next : Option Nat := none
  failures : Option LoopEdge := none
  tries : List Clause := []
  raising : Bool := false
  errorKind : Ty := builtinErrorType
  caught : List (Ty × LoopEdge) := []
  phantom : Bool := false
  path : Option Way := none
  deriving BEq

/-- The monad of the checker: it reads and updates the state, and may reject
the program. -/
abbrev CheckM := StateT State (Except CheckError)

/-- A raising operation needs either a handler or a raising caller.
Check this only after the actual call has resolved (#974). The error has the
type `t`. -/
def checkRaises (raises : Bool) (t : Ty := builtinErrorType) : CheckM Unit := do
  if raises && !(← get).raises then throw .raisingCall
  if raises then modify ({ · with raising := true, errorKind := t })

/-- Whether `e` is a literal of a list or an array, which builds each
literal among its elements in its turn where it initializes a value
(`standing`, #1397): what such an inner literal's elements read is read
when it is built, before a later element changes it. -/
def standingLiteral : Expr → Bool
  | .list t _ | .withDrops (.list t _) .. => (t matches .list _ | .array ..)
  | _ => false

/-- The element of a literal `[a]` of one `Int`, wrapped with its drops or
in a named temporary or not, which is read as `a` is. -/
def intSingle? : Expr → Option Expr
  | .list .int [a] | .temp _ (.list .int [a]) | .withDrops (.list .int [a]) _ _ _ => some a
  | _ => none

/-- Whether the element `e` of a literal that stands is a literal, which is
built in its turn. A literal `[e]` of one `Int` is read as `e` is. -/
def builtInTurn (e : Expr) : Bool :=
  (intSingle? e).isNone && e matches .list .. | .withDrops (.list ..) ..

/-- Runs `x` with the flag that `flag` reads and `put` writes set to `b`,
and restores it after. -/
def withFlag {α : Type} (flag : State → Bool) (put : State → Bool → State) (b : Bool)
    (x : CheckM α) : CheckM α := do
  let s := flag (← get)
  modify (put · b)
  let r ← x
  modify (put · s)
  pure r

/-- Runs `x` with `standing` set to `b`, and restores it after. -/
def withStanding {α : Type} (b : Bool) (x : CheckM α) : CheckM α :=
  withFlag (·.standing) ({ · with standing := · }) b x

/-- Runs `x` with `slotted` set to `b`, and restores it after. -/
def withSlotted {α : Type} (b : Bool) (x : CheckM α) : CheckM α :=
  withFlag (·.slotted) ({ · with slotted := · }) b x

/-- Runs a check of the flow stage `k` on a reachable path, in the
flow phase from that stage onward. After
every incoming path returns, the suffix is still typed but has no
reachable ownership state to validate. -/
def flowCheckAt (k : Stage) (check : CheckM Unit) : CheckM Unit := do
  let s ← get
  if s.live && s.phase == .flow && (k == .uses || s.stage == .ends) then check

/-- Runs `check`, a check of a use in the flow phase (`flowCheckAt`). -/
def flowCheck (check : CheckM Unit) : CheckM Unit := flowCheckAt .uses check

/-- Rejects with `err`, an error of the stage `k` of the flow phase
(`flowCheckAt`). -/
def flowThrowAt (k : Stage) (err : CheckError) : CheckM Unit := flowCheckAt k (throw err)

/-- Rejects with `err`, the error of a use in the flow phase. -/
def flowThrow (err : CheckError) : CheckM Unit := flowThrowAt .uses err

/-- Sets the state `s`, an earlier one, but keeps what the instantiation
phase has recorded since (`InstEvent`), and what the `break` and
`continue` statements of the innermost loop's body, the failures of the
case around the point and the error edges found since leave. -/
def restoreKeeping (s : State) : CheckM Unit :=
  modify fun cur => { s with events := cur.events, breaks := cur.breaks, continues := cur.continues,
                             failures := cur.failures, tries := cur.tries }

/-- Runs `x` in the type phase, as the compiler types what it checks, and
then goes on in the phase it was in: what only a later phase checks, a use
of an uninitialized value or a constant index out of range, is skipped. -/
def inTypePhase {α : Type} (x : CheckM α) : CheckM α := do
  let s ← get
  modify ({ · with phase := .type })
  let r ← x
  modify ({ · with phase := s.phase })
  pure r

/-- Runs `check`, a check of the instantiation phase, only in that phase. -/
def instCheck (check : CheckM Unit) : CheckM Unit := do
  if (← get).phase == .inst then check

/-- Rejects with `err`, an error of the instantiation phase in the body
being checked, which comes before its calls. -/
def instThrow (err : CheckError) : CheckM Unit := instCheck (throw err)

/-- Records the event `e` in the instantiation phase, the latest first. -/
def instRecord (e : InstEvent) : CheckM Unit := do
  let s ← get
  if s.phase == .inst then set { s with events := e :: s.events }

/-- The variable a place starts from, and the path from it to the place.
The elements of a list, an array or a tuple are not parts that the checker follows:
the path to a place inside an element stops there. `p^`
before a field or a method is the place `p`. -/
def splitPlace : Place → Name × Path
  | .var x | .deref x _ => (x, [])
  | .field p f => let (x, path) := splitPlace p; if indexed p then (x, path) else (x, path ++ [f])
  | .index p _ => splitPlace p
  | .transferred p => splitPlace p
where
  /-- Whether the place goes through an element of a list, an array or a
  tuple. -/
  indexed : Place → Bool
    | .var _ | .deref .. => false
    | .field p f => indexed p || (isElementField f && !movesApart (splitPlace p).1)
    | .index _ _ => true
    | .transferred p => indexed p

/-- Whether the place `p` is reached through `q^`, which the compiler
borrows as a value that cannot be changed. -/
def throughTransfer : Place → Bool
  | .var _ | .deref .. => false
  | .field p _ | .index p _ => throughTransfer p
  | .transferred _ => true

/-- Whether the place `p` goes through an element of a place reached
through `q^`, as `q^.l[0]` does: the compiler passes `q^` to the getter as
a value that cannot be changed, unlike `q^.f` (#931). -/
def elementThroughTransfer : Place → Bool
  | .var _ | .deref .. | .transferred _ => false
  | .field p _ => elementThroughTransfer p
  | .index p _ => throughTransfer p

/-- Whether a reference bound directly to `p` may change its slot. A
counter itself can be aliased mutably, and no element reached through
a transfer can. Inference and validation use the same rule (#1029). -/
def mutableBinding (p : Place) (mutable counter : Bool) : Bool :=
  if p matches .var _ then mutable || counter
  else mutable && !elementThroughTransfer p

/-- The place of the part `path` of the variable `x`: the inverse of
`splitPlace` for a place that goes through no element. -/
def partPlace (x : Name) (path : Path) : Place := path.foldl .field (.var x)

/-- The parts among `us` strictly below the part `q`, as paths from `q`. -/
def below (q : Path) (us : List Path) : List Path :=
  (us.filter fun u => q.isPrefixOf u && u != q).map (·.drop q.length)

/-- The parts among `us` at or below the part `q`, as paths from `q`. -/
def atOrBelow (q : Path) (us : List Path) : List Path :=
  (us.filter (q.isPrefixOf ·)).map (·.drop q.length)

/-- The parts of the part `q` among the parts `hs` of a variable, such as
those that may hold a value or those uninitialized, as paths from `q`: the
whole of `q` when a part of `hs` is `q` or above it. -/
def partsWithin (q : Path) (hs : List Path) : List Path :=
  if hs.any (·.isPrefixOf q) then [[]] else below q hs

/-- The parts among `hs` strictly above the part `q`. -/
def above (q : Path) (hs : List Path) : List Path :=
  hs.filter fun h => h.isPrefixOf q && h != q

/-- The parts from `u` down to the part above `q`, which assigning `q`
builds from their fields when `u`, above `q`, is uninitialized. -/
def piecesTo (u q : Path) : List Path :=
  (List.range (q.length - u.length)).map fun k => q.take (u.length + k)

/-- The union of two lists, as sets. -/
def union {α : Type} [BEq α] (a b : List α) : List α := a ++ b.filter (!a.contains ·)

/-- Whether the part `q` of a variable whose uninitialized parts are `us` is
initialized: no uninitialized part is above or below it. -/
def initialized (us : List Path) (q : Path) : Bool :=
  us.all fun u => !(u.isPrefixOf q || q.isPrefixOf u)

/-- The uninitialized parts once the part `q` is uninitialized too: parts
below `q` are subsumed by it. -/
def uninitialize (us : List Path) (q : Path) : List Path :=
  if us.any (·.isPrefixOf q) then us else q :: us.filter (!q.isPrefixOf ·)

/-- The type of the part `path` of a value of type `t`, or `unknown` when the
path does not name a part. -/
def partTy (prog : Program) (t : Ty) : Path → Ty
  | [] => t
  | f :: rest => match fieldOf prog t f with
    | .ok ft => partTy prog ft rest
    | .error _ => .unknown

/-- The uninitialized parts that remain of a part of type `t` when its part
`rest` is initialized and the others are not: for each field on the way
down, the other fields of its struct. -/
def remainder (prog : Program) (t : Ty) : Path → List Path
  | [] => []
  | f :: rest =>
    let others := (fieldNames prog t).filter (· != f) |>.map ([·])
    let ft := match fieldOf prog t f with
      | .ok ft => ft
      | .error _ => .unknown
    others ++ (remainder prog ft rest).map (f :: ·)

/-- The uninitialized parts once the part `q`, of a variable of type `t`, is
initialized. Parts below `q` are initialized with it. An uninitialized part
`u` above `q` is split: `u` is replaced by the parts of `u` that are not on
the way down to `q`, which stay uninitialized. -/
def initPart (prog : Program) (us : List Path) (t : Ty) (q : Path) : List Path :=
  let us := us.filter (!q.isPrefixOf ·)
  match us.find? (·.isPrefixOf q) with
  | none => us
  | some u =>
    us.erase u ++ (remainder prog (partTy prog t u) (q.drop u.length)).map (u ++ ·)

end MojoGrimoire.Check
