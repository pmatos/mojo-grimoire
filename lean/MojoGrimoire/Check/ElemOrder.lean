import MojoGrimoire.Check.ArgLoad
import MojoGrimoire.Check.Elems
import MojoGrimoire.Check.Methods
import MojoGrimoire.Check.Pass
import MojoGrimoire.Check.TypedAhead

/-!
The order of the errors among the elements of a literal (#96 part 11, #335).
A literal that fails in the type phase types its elements' own expressions
first, and one with no type expected then builds its inner literals. When
the error came from such an expression, or from such an inner literal,
doing so again would only find it again, at each level of a nesting. So the
check of an element marks its error (`CheckError.settled`): one of its own
expression comes first as it is (`markOwn`), and one of an inner literal
that was built comes once the own expressions of the elements after it are
typed (`laterOwn`). An error with no mark is one of the literal's own match.
A literal, or a place, that is an index has an order of its own (`indexCheck`).
Every check that a literal's error leaves takes the mark off (`plainly`), so
no other code meets one.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The error `err` without its mark. -/
def CheckError.plain : CheckError → CheckError
  | .settled _ err => err
  | err => err

/-- The error `err` marked, when it is one of the type phase and has no mark
yet: as one of an inner literal that was built when `built` holds, and else
as one of an element's own expression. -/
def CheckError.mark (built : Bool) (err : CheckError) : CheckError :=
  if err matches .settled .. || err.phase != .type then err else .settled built err

/-- Runs `x`, the check of a literal, for a caller that is no literal: its
error has no mark. -/
def plainly {α : Type} (x : CheckM α) : CheckM α :=
  tryCatch x fun err => throw err.plain

/-- Runs `x`, the check of a literal, for a caller that puts only the own errors
of its elements in order: any other error has no mark. -/
def ownMarks {α : Type} (x : CheckM α) : CheckM α :=
  tryCatch x fun err => throw (if err matches .settled false _ then err else err.plain)

/-- Runs `x`, which types an element's own expression, and marks its error as
one that comes first. -/
def markOwn {α : Type} (x : CheckM α) : CheckM α :=
  tryCatch x fun err => throw (err.mark false)

/-- Whether typing the element `e` on its own (`ownArgs`) finds each error of
its check, but for the copy of its value: not for a literal, whose match
is none of its own expressions, a subscript read late (`lateGetter`), whose
match waits, nor a name of several functions (`unsettled`). -/
def ownForm (prog : Program) : Expr → Bool
  | .withDrops e .. => ownForm prog e
  | .list .. => false
  | .call f _ => !lateGetter prog f
  | e => !unsettled e

/-- Whether the error `err` of the check of the element `e`, by reference
when `asRef` holds, is one that typing `e` on its own finds. The copy of a
place, or of the value that a call returns a reference to, is not, nor is an
error that the drops around `e` may have. -/
def ownFault (prog : Program) (e : Expr) (asRef : Bool) (err : CheckError) : CheckM Bool := do
  let dropped := e matches .withDrops .. && err matches .transferFromElement _ | .immutablePlace _
  if !ownForm prog e || dropped then return false
  if asRef || !copyTier err then return true
  let rec value : Expr → Expr
    | .withDrops e .. => value e
    | e => e
  match value e with
  | .place _ => pure false
  | v => pure !(← returnsRef prog v)

/-- Runs `x`, the check of the element `e` of a literal, by reference when
`asRef` holds, and marks its error when it is one of `e`'s own expression
(`ownFault`). Where `element` does not hold, `x` runs as it is. -/
def ownValue {α : Type} (prog : Program) (element : Bool) (e : Expr) (asRef : Bool) (x : CheckM α) :
    CheckM α :=
  if element then tryCatch x fun err => do
    throw (if ← ownFault prog e asRef err then err.mark false else err)
  else x

/-- Whether an argument of `callee`, obtained as `load` with `rest` after it, is
an element of a literal (`elementCallee`), whose errors are marked. -/
def isElement (callee : Name) (load : ArgLoad) (rest : Option (CheckError → CheckM Unit)) : Bool :=
  rest.isNone && elementCallee callee && !(load matches .call)

/-- Runs `x`, a part of the own expression of an argument of `callee`, and marks
its error where the argument is an element of a literal (`isElement`). -/
def elementOwn {α : Type} (callee : Name) (load : ArgLoad) (rest : Option (CheckError → CheckM Unit))
    (x : CheckM α) : CheckM α :=
  if isElement callee load rest then markOwn x else x

/-- Rejects a literal `es` of `Int`s as `rejectIntElems` does, with the error of
an element's own expression, which `typePlace` and `check` check, marked. -/
def rejectOwnInts (prog : Program) (fit : Fit) (es : List Expr)
    (typePlace : Below Place Unit es) (check : Below Expr Ty es) : CheckM Unit :=
  rejectIntElems prog fit es (fun p h => markOwn (typePlace p h)) fun a h => ownValue prog true a false (check a h)

/-- Checks the first element `e` of a literal with no type expected, a value
that is no literal, given `check`, which checks it as a value (`false`) or by
reference (`true`). A call that returns a reference is checked by reference
once, and its result then copied (`copiesRef`). -/
def firstValue (prog : Program) (e : Expr) (check : Bool → CheckM Ty) : CheckM Ty := do
  if ← copiesRef prog e then
    let u ← ownValue prog true e true (check true)
    requireImplicitCopy prog u
    pure u
  else ownValue prog true e false (check false)

/-- Runs `x`, the check of an element, with elements after it whose own
expressions `typing` types: they come before the error of an inner literal
that was built. -/
def laterOwn {α : Type} (typing : CheckM Unit) (x : CheckM α) : CheckM α :=
  tryCatch x fun err => do
    if err matches .settled true _ then markOwn (inTypePhase typing)
    throw err

/-- Runs `x`, the check of an argument obtained as `load`. An element of a
literal has elements after it, whose own expressions `typing` types
(`laterOwn`); the argument of a call puts what comes after it in order
itself (`argRest`). -/
def elementArg {α : Type} (load : ArgLoad) (typing : CheckM Unit) (x : CheckM α) : CheckM α :=
  match load with
  | .operand => laterOwn typing x
  | _ => x

/-- Runs `check`, which checks a literal of a written type: an error of its
match comes after those that `typing` finds in the elements' own expressions
(`typedFirst`). -/
def typedOrder {α : Type} (typing : CheckM Unit) (check : CheckM α) : CheckM α :=
  tryCatch check fun err => do
    unless err matches .settled false _ do
      if err.plain.phase == .type then markOwn (inTypePhase typing)
    throw (if err matches .settled false _ then err else err.plain)

/-- Runs `check`, which checks a literal with no type expected. An error of
its match comes after those that `typing` finds in the elements' own
expressions, then those of the inner literals, which `elems` builds; an
implicit copy comes last, after a misfit that `check` finds without the
checks of copies (`copyLast`). The literal is then built, for one that holds
it. -/
def openOrder {α : Type} (typing elems : CheckM Unit) (check : CheckM α) : CheckM α :=
  tryCatch check fun err => do
    unless err matches .settled .. || err.phase != .type do
      markOwn (inTypePhase typing)
      tryCatch (inTypePhase elems) fun err => throw (err.mark true)
      if err matches .implicitCopy _ | .recursiveStruct _ then
        modify ({ · with copyChecks := false })
        tryCatch (discard check) fun err => throw (.mark true err.plain)
    throw (err.mark true)

/-- Runs `check`, which checks a literal passed to `len`: an error of its
match comes after those that `typing` finds in the elements' own
expressions, and one of the tier of copies after its misfits
(`tierLast`). -/
def lenOrder {α : Type} (typing : CheckM Unit) (check : CheckM α) : CheckM α :=
  tryCatch check fun err => do
    if err matches .settled false _ then throw err
    let err := err.plain
    if err.phase == .type then markOwn (inTypePhase typing)
    throw (← retryCopies (plainly check) err)

/-- Runs `check`, the match of the index `i` of a place of type `base`. Its error
comes after those that `typing` finds in the own expressions of the elements
of a literal: `l[[True, nope]]` is an unknown name. For a list or range,
whose `__getitem__` takes no literal, its misfit then comes before the copies
that its match makes, but the copies in the indices of a place come first:
`check` has put those in order already. -/
def indexOrder {α : Type} (prog : Program) (base : Option Ty) (i : Expr) (typing : CheckM Unit) (check : CheckM α) :
    CheckM α :=
  tryCatch check fun err => do
    if err matches .settled false _ then throw err.plain
    let err := err.plain
    if err.phase == .type then inTypePhase typing
    if let .place p := i then if !(← throughGetter prog p) then throw err
    if (base matches some (.list _)) || (base.bind rangeType?).isSome then
      throw (← retryCopies (plainly check) err)
    throw err

/-- The index literal `e` with no type expected of it or of a literal in it, where
inference typed each `Int`. -/
def opened : Expr → Expr
  | .list .int es => .list .unknown (es.attach.map fun ⟨e, _⟩ => opened e)
  | e => e

theorem sizeOf_opened (e : Expr) : sizeOf (opened e) ≤ sizeOf e := by
  fun_induction opened e with
  | case1 es ih =>
    have less : ∀ (xs : List Expr) (h : ∀ x ∈ xs, x ∈ es),
        sizeOf (xs.attach.map fun ⟨e, _⟩ => opened e) ≤ sizeOf xs := by
      intro xs h
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x xs rest =>
        have tail := rest fun y mem => h y (.tail _ mem)
        have head := ih x (h x (.head _))
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.cons.sizeOf_spec] at tail ⊢
        omega
    rw [Expr.list.sizeOf_spec, Expr.list.sizeOf_spec, Ty.unknown.sizeOf_spec]
    exact Nat.add_le_add (Nat.add_le_add_left (Ty.sizeOf_pos .int) 1) (less es fun _ h => h)
  | case2 => exact Nat.le_refl _

/-- Runs `check`, the match of the index `i` of an array. The compiler builds the
index first, as it would with no type expected (`built`), and asks whether a
call in it may raise only then, as `typing` its elements does: `a[[True, 1]]`
and `a[[True, r(1)]]` are clashes of their elements. The match comes last. An
error of an element's own expression, but for such a call, is what `built`
would find first. -/
def arrayOrder {α : Type} (i : Expr) (typing : CheckM Unit) (built : CheckM Ty) (check : CheckM α) : CheckM α :=
  tryCatch check fun err => do
    let raising := err.plain matches .raisingCall
    if raising || (i matches .list ..) && !(err matches .settled false _) then
      let raises := (← get).raises
      inTypePhase do
        modify ({ · with raises := true })
        discard (plainly built)
        unless raising do
          modify ({ · with raises })
          typing
    throw err.plain

/-- Checks the index `i` of a place of type `base`, given the checks of it:
`typing` types the elements of a literal, `value` checks `i` as a value or by
reference, `literal` a literal as it is, `built` one with no type expected
(`opened`), and `arg` checks `i` as an argument of `__getitem__`. An `Int`
place copies freely: a copy that fails there is one in its own indices, which
`placeCopyLast` need not look for again. -/
def indexCheck (prog : Program) (base : Option Ty) (i : Expr) (typing : CheckM Unit)
    (value late : Bool → CheckM Ty) (literal built : CheckM Ty) (arg : Fit → CheckM Unit) : CheckM Unit := do
  let fit := base.elim .call (callFit · "__getitem__")
  if fit matches .call then
    if i matches .list .. then indexOrder prog none i typing (placeCopyLast i fun _ => ownMarks literal)
    else if i matches .place _ then
      if (← operandTy prog i) == some .int then expect .int (← late false) else placeCopyLast i late
    else placeCopyLast i late
  else
    let check := if i matches .place _ | .list .. | .str _ then arg fit
      else resultCopyLast i fit .int value (returnsRef prog i)
    if base matches some (.array ..) then
      arrayOrder i typing (if i matches .list .. then built else value true) check
    else if i matches .place _ | .list .. | .str _ then indexOrder prog base i typing check
    else check

/-- Whether the error of a literal passed to `callee` keeps its mark, since a
literal holds it, or an index is it, which puts it in order (`indexOrder`). -/
def keepsMark (callee : Name) : Bool :=
  elementCallee callee || callee == "__getitem__"

/-- Runs `x`, the match of an argument of `callee` that is a literal, open
when no type is written for it, deferred as `deferMatch?` says. An error of
an element's own expression comes at once. With nothing after the literal, a
literal that initializes a `Bool` that no initializer of it takes
(`expectLiteralArg`) still lets its later elements' misfits come first, as
for an operand (`retryCopies`): `bs == [[1], [x]]` is a type mismatch. An
error of the tier of copies in such an operand comes once `typing` has typed
all its elements: `xs == [r[p], nope]` is an unknown variable. An element of a
literal, and an index, do not try again: what holds them does (`keepsMark`),
and only an open literal is one that it builds. -/
def deferList? {α : Type} (callee : Name) (opened : Bool) :
    Option (CheckError → CheckM Unit) → CheckM Unit → CheckM α → CheckM α
  | some rest, typing, x => tryCatch x fun err => do
    if err matches .settled false _ then throw err.plain
    throw (← deferredError rest (plainly x) err.plain (inTypePhase typing))
  | none, typing, x => tryCatch x fun err => do
    if keepsMark callee then throw (if err matches .settled true _ && !opened then err.plain else err)
    if err matches .settled false _ then throw err.plain
    let err := err.plain
    if copyTier err then inTypePhase typing
    throw (← if err matches .noMatchingInit .bool then retryCopies (plainly x) err else pure err)

end MojoGrimoire.Check
