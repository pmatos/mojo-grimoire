import MojoGrimoire.Check.FunValue

/-!
The order of the errors among a call's arguments (#89, #96 part 9, #335).
The compiler types the own expression of every argument before it
matches any argument with its parameter, then reports the number of
arguments, then a misfit of a match, and only then an implicit copy.

The checker checks each argument's own expression once, as it reaches
it, and an error inside it comes at once. The match of an argument with
its parameter, its conversion, its mutability and its copy, waits when it
fails in the type phase (`deferMatch`): the own expressions of the
arguments after it are typed first, and when it is an implicit copy, a
misfit of a later match comes first (`misfitRest`). A call that returns a
reference is checked by reference once, and the copy of its result is a
match (`copiesRef`). So a failing argument is checked once, and a chain of
failing nested calls is checked once at each level. An argument checked
on its own, such as an index or an operand, or an element of a literal,
has no arguments after it, and its match does not wait (`deferMatch?`).
The elements of a literal argument are not yet checked once (#335 part 3),
nor is a call of a method whose receiver holds an index, which is checked
again by reference as `resultCopyLast` does, so a chain of them still
doubles at each level.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the error `err` of an argument's match comes as an implicit copy
does, after every argument's misfit: an implicit copy, a literal that
initializes a `Bool` that no initializer of it takes (`expectLiteralArg`,
#883), a rejected cycle that a copy finds (`requireImplicitCopy`, #1417),
and a function conversion available only to a name (`lateFnConversion`,
#1398, #1413). -/
def copyTier : CheckError → Bool
  | .implicitCopy _ | .noMatchingInit .bool | .recursiveStruct _ => true
  | .typeMismatch e a => lateFnConversion e a
  | _ => false

/-- Runs `x` while copies are not checked, so that its errors of the tier
of copies (`copyTier`) pass. -/
def withoutCopies {α : Type} (x : CheckM α) : CheckM α := do
  let copies := (← get).copyChecks
  modify ({ · with copyChecks := false })
  let a ← x
  modify ({ · with copyChecks := copies })
  pure a

/-- The error that `x`, a match that failed with `err`, reports once its
errors of the tier of copies (`copyTier`) step aside: while copies are
checked, `x` is run again without them, and the first error it then finds
comes in the stead of `err`. With copies already off, as inside such a
run, `err` stands, so a nesting of failed matches runs each once more. -/
def retryCopies {α : Type} (x : CheckM α) (err : CheckError) : CheckM CheckError := do
  unless (← get).copyChecks && copyTier err do return err
  let err ← tryCatch (do modify ({ · with copyChecks := false }); discard x; pure err) pure
  modify ({ · with copyChecks := true })
  pure err

/-- Runs `x`, and reports an error of the tier of copies (`copyTier`) only
when `x` without the checks of copies finds no other (`retryCopies`). -/
def tierLast {α : Type} (x : CheckM α) : CheckM α :=
  tryCatch x fun err => do throw (← retryCopies x err)

/-- Runs `check`, the match of one argument, which no other follows. A misfit
of it comes before an error of the tier of copies (`copyTier`), but after an
error that `typing` finds in the argument's own expressions. -/
def misfitBeforeCopies {α : Type} (typing : CheckM Unit) (check : CheckM α) : CheckM α :=
  tryCatch check fun err => do
    if copyTier err then inTypePhase typing
    throw (← retryCopies check err)

/-- Runs `check`, the match of an index of a place of type `base`. For a
list or range, whose `__getitem__` takes no literal, its misfit comes before
the copies that its match makes, but after an error that `typing` finds in
the own expressions of its elements. An index of an array, or of another
type, keeps its elements' copies first, since the compiler converts the
literal to the element type there (#386). -/
def listIndexOrder {α : Type} (base : Option Ty) (typing : CheckM Unit) (check : CheckM α) :
    CheckM α :=
  if (base matches some (.list _)) || (base.bind rangeType?).isSome then
    misfitBeforeCopies typing check
  else check

/-- The error that `x`, the match of an argument with its parameter, reports
once it failed with `err`. An error of a later phase than the type phase
comes at once, as the arguments are checked in order then. In the type
phase, the error waits: `first` runs, and an error that it finds comes
first; then an implicit copy, or an error of its tier, is matched again
without copies (`retryCopies`), and a misfit found so comes in its stead;
then `rest` checks what comes after the argument (`misfitRest`), and an
error that it finds comes first. -/
def deferredError {α : Type} (rest : CheckError → CheckM Unit) (x : CheckM α) (err : CheckError)
    (first : CheckM Unit := pure ()) : CheckM CheckError := do
  unless err.phase == .type do return err
  first
  let err ← retryCopies x err
  rest err
  pure err

/-- Runs `x`, the match of an argument with its parameter, and when it
fails, reports the error that waits for what comes after the argument
(`deferredError`). -/
def deferMatch {α : Type} (rest : CheckError → CheckM Unit) (x : CheckM α) : CheckM α :=
  tryCatch x fun err => do throw (← deferredError rest x err)

/-- Runs `x`, the match of an argument, deferred as `deferMatch` says when
`rest` checks what comes after the argument, after `typing` types the
argument's own expression if it was not yet checked; and as it is when
there is nothing after it. An error that `typing` finds comes before the
match is tried again without copies, which it would make vain: a call's
literal that initializes a `Bool`, `h(f([1]), s)`, is reported where the
call is typed. -/
def deferMatch? {α : Type} : Option (CheckError → CheckM Unit) → CheckM Unit → CheckM α → CheckM α
  | none, _, x => x
  | some rest, typing, x => tryCatch x fun err => do
    throw (← deferredError rest x err (inTypePhase typing))

/-- Runs `x`, the check of the operand `e`. The getter of a subscript read
late (`lateGetter`) is called only with the operation that takes `e`, so
what its match makes in the tier of copies (`copyTier`) waits as a match of
that operation does (`deferredError`), when `rest` checks what comes after
`e`. `typing` types `e`'s own expression, in which such an error of an
inner call stands (#1398). -/
def lateCheck {α : Type} (prog : Program) (rest : Option (CheckError → CheckM Unit))
    (typing : CheckM Unit) (e : Expr) (x : CheckM α) : CheckM α :=
  match rest, e with
  | some rest, .call f _ | some rest, .withDrops (.call f _) .. =>
    if lateGetter prog f then tryCatch x fun err => do
      throw (← if copyTier err then deferredError rest x err (inTypePhase typing) else pure err)
    else x
  | _, _ => x

/-- Passes `e`, a subscript read late (`lateGetter`), to a `mut` parameter
of type `t` (#1582): its getter's result, which `check` types, is a
temporary that the setter, which takes its receiver `mut`, stores back; it
reads late what the getter reads. The receiver of a getter that returns a
reference into it must be mutable here, as a place passed `mut` must; that
of a setter is checked once the whole call matches, when the setter is
called (`recheckBack`), so a misfit of this argument or a later one comes
first. Its match waits as `deferMatch?` says, when `rest` checks what comes
after it, as that of a place passed `mut` does. Any other value gives
none. -/
def lateMutArg (prog : Program) (fit : Fit) (t : Ty) (e : Expr) (check : CheckM Ty)
    (rest : Option (CheckError → CheckM Unit)) : CheckM (Option (List Place × Nat)) := do
  let some (g, q) := (match e with
    | .call g (.place q :: _) | .withDrops (.call g (.place q :: _)) .. => some (g, q)
    | _ => none) | pure none
  unless lateGetter prog g do return none
  let u ← check
  if refElement prog g then deferMatch? rest (pure ()) (requireMutableArg prog q fit)
  deferMatch? rest (pure ()) (expectBound prog fit t u)
  pure (some (← lateLocs prog e, ← mark))

/-- Whether `callee` is the one that the elements of a literal are checked
for, a list's or an array's (`checkArgs`, `literalCallee`). -/
def elementCallee (callee : Name) : Bool :=
  callee == "List" || callee == "Array" || callee == literalCallee

/-- Runs the check `x` of the argument `e` of `callee`. Only a wrapped
literal among the elements of a literal that stands also stands. -/
def asElement {α : Type} (callee : Name) (e : Expr) (x : CheckM α) : CheckM α := do
  withStanding ((← get).standing && elementCallee callee && builtInTurn e) x

/-- Runs `x`, the match of a literal argument, deferred as `deferMatch?`
says. With nothing after it, a literal that initializes a `Bool` that no
initializer of it takes (`expectLiteralArg`) still lets its later
elements' misfits come first when `retry` holds, as for an operand
(`retryCopies`): `bs == [[1], [x]]` is a type mismatch. An error of the
tier of copies in such an operand comes once `typing` has typed all its
elements: `xs == [r[p], nope]` is an unknown variable. An element of a
literal does not try again: the literal that holds it is tried again as a
whole. -/
def deferList? {α : Type} (retry : Bool) :
    Option (CheckError → CheckM Unit) → CheckM Unit → CheckM α → CheckM α
  | none, typing, x => if retry then tryCatch x fun err => do
      if copyTier err then inTypePhase typing
      throw (← if err matches .noMatchingInit .bool then retryCopies x err else pure err)
    else x
  | some rest, typing, x => deferMatch? (some rest) typing x

/-- What comes after an argument whose match failed with `err`: the own
expressions of the arguments after it, which `typing` types in the type
phase, and when `err` is an implicit copy or of its tier (`copyTier`),
their matches, which `check` checks without copies, so that a misfit among
them comes first. -/
def misfitRest {α : Type} (typing : CheckM Unit) (check : CheckM α) (err : CheckError) :
    CheckM Unit := do
  inTypePhase typing
  if copyTier err then
    modify ({ · with copyChecks := false })
    discard check

/-- The error that the check of the value `e`, an argument, as a value
reports once it failed with `err` (`resultArg`). The implicit copy of the
value that a call returns a reference to, which `retry` says it may, is
part of its match: when the check by reference passes, its type's misfit,
and else the copy, waits as `deferMatch` says. -/
def resultError (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (rest : CheckError → CheckM Unit) (err : CheckError) : CheckM CheckError := do
  if err matches .implicitCopy _ && e matches .call .. | .method .. then
    if ← retry then
      let u ← tryCatch (check true) fun _ => throw err
      deferMatch rest (do expectArg fit t u; throw err : CheckM Unit)
  pure err

/-- What comes after an argument loaded as `load`, when its match waits:
`rest` for an argument of a call, and nothing for an element of a literal,
whose order is kept as it was (#335 part 3). -/
def argRest (load : ArgLoad) (rest : CheckError → CheckM Unit) : Option (CheckError → CheckM Unit) :=
  match load with
  | .operand => none
  | _ => some rest

/-- Rejects, in the type phase, a call of `f` whose arguments have turns
(`calleeTurns`) by the first misfit in the order of the parameters, those of
the types before the implicit copies: `checks` checks each argument against
its parameter among `params`, both in the order of the text. The state is
left as it was. -/
def misfitsInTurn (f : Name) (params : List Param) (checks : List (Param → CheckM Unit)) :
    CheckM Unit := do
  let ts := (calleeTurns f).1
  let s ← get
  if ts.isEmpty || s.phase != .type then return
  for copies in [false, true] do
    modify ({ · with copyChecks := copies && s.copyChecks })
    for (check, p) in inTurn ts (checks.zip params) do check p
    set s

/-- Whether the place `p` is a variable or a field of one: it holds no
index, so checking its indices changes nothing. -/
def unindexed : Place → Bool
  | .var _ => true
  | .field p _ => unindexed p
  | _ => false

/-- Whether the method `m`, called with `n` arguments on the place `p`
that holds no index, returns a reference that stays live
(`Signature.liveRef`), as its signature says, in the state `s`. -/
def methodRef (prog : Program) (p : Place) (m : Name) (n : Nat) (s : State) : Bool :=
  unindexed p && match (placeTy prog p).run s with
    | .ok (t, _) => (methodSig prog t m n).toOption.any Signature.liveRef
    | .error _ => false

/-- Whether `e` is a call, or a call of a method on a place that holds no
index, that returns a reference that stays live (`Signature.liveRef`), as
its signature says, leaving the state as it was. Then checking `e` as a value is checking it by reference and
then copying its result (`refResult`), and both are known before `e` is
checked. -/
def copiesRef (prog : Program) (e : Expr) : CheckM Bool := do
  let s ← get
  pure (match e with
    | .call f _ => (callSig prog f).toOption.any Signature.liveRef
    | .method p m args => methodRef prog p m args.length s
    | _ => false)

/-- Checks the value `e`, an argument, given `check`, as `resultCopyLast`
does, but with its type's misfit and the implicit copy of the value that a
call returns a reference to as its match, deferred (`deferMatch`), which
`rest` follows. A call that `copiesRef` says returns a reference is checked
by reference once, and the copy of its result is a match after its misfit;
any other value is checked as a value, and its returned reference is
checked again by reference only for its copy (`resultError`). -/
def resultArg (prog : Program) (e : Expr) (fit : Fit) (t : Ty) (check : Bool → CheckM Ty)
    (retry : CheckM Bool) (rest : CheckError → CheckM Unit) : CheckM Unit := do
  if ← copiesRef prog e then
    let u ← check true
    deferMatch rest (expectArg fit t u)
    deferMatch rest (requireImplicitCopy prog u)
  else
    let u ← tryCatch (check false) fun err => do throw (← resultError e fit t check retry rest err)
    deferMatch rest (expectArg fit t u)

/-- Checks the value `e`, an argument, as `resultArg` does when `rest`
checks what comes after it, and as `resultCopyLast` does otherwise. -/
def valueArg (prog : Program) (rest : Option (CheckError → CheckM Unit)) (e : Expr) (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool) : CheckM Unit :=
  match rest with
  | none => resultCopyLast e fit t check retry
  | some rest => resultArg prog e fit t check retry rest

/-- Runs `x`, the check of the argument `e` of `callee` for `prm`, as
`lateCheck` does, taking a list literal's element type (`asElement`) and
requiring a literal type where the callee takes only one (`staticArg`). A
literal that `prm` views fits it (`Param.viewsLiteral`).
Without the checks of copies, a misfit of a value with `prm` counts as an
error of `x`, so that it comes before the copies of a subscript read late.
An argument passed `ref` as the index of a late getter is evaluated in
its turn (`withTurn`), so that the changes of its late getters do not
wait for the call (`slotted`). -/
def lateArg (prog : Program) (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit)
    (callee : Name) (e : Expr) (fit : Fit) (prm : Param) (x : CheckM Ty) : CheckM Ty :=
  lateCheck prog rest typing e do
    let x := withTurn prog callee prm e x
    let t ← staticArg callee prm (← asElement callee e x)
    let t := if prm.viewsLiteral e then prm.ty else t
    unless (← get).copyChecks || prm.conv matches .mutable | .ref do expectArg fit prm.ty t
    pure t

/-- Checks a value argument at its parameter convention, including the
implicit copy of a returned reference and the mutability of a transferred
place. Its match waits as `deferMatch?` says, when `rest` checks what comes
after it: a string literal's misfit and a convention that takes no value
come before `e` is checked, and wait for `typing`, which types it; so does
a value passed `mut`. A located value passed `mut` must be mutable before
its type is matched (#884), but for a late getter whose setter stores its
result back (`storedGetter`), not taken in its turn (`argTurn`): when the
reference it returns may not be changed through, the setter stores it
back, once the call is done (`recheckBack`). A late getter built in its turn into a value
of its own (`argTurn`) is a temporary then, no element that its setter
stores back, and reads no place late. `T(copy=x)` copies a returned reference explicitly. -/
def passExprArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (e : Expr)
    (check : Bool → CheckM Ty) (mutableTransfer : CheckM Unit) (typing : CheckM Unit := pure ())
    (rest : Option (CheckError → CheckM Unit) := none) : CheckM (List Place × Nat) := do
  if let .str s := e then
    if fit matches .overload _ && !converts (.str s) prm.ty then
      deferMatch? rest typing (throw (fit.misfit (CheckError.typeMismatch prm.ty (.str s))))
  if prm.conv == .out then
    deferMatch? rest typing (throw (CheckError.invalidConvention callee))
  let check := fun r => lateArg prog rest typing callee e fit prm (check (r || isCopyMaker callee))
  let built := argTurn prog callee (some prm) e == .built
  match ← if passedByValue prog prm then pure none else locOf prog e with
  | some (os, mq) =>
    let t ← check true
    if prm.conv == .mutable && !mq && !(storedGetter prog e && argTurn prog callee (some prm) e == .late) then
      deferMatch? rest (pure ()) (throw (fit.misfit (CheckError.immutablePlace (os.headD (.var callee)))))
    deferMatch? rest (pure ())
      (if prm.conv matches .mutable | .ref then expectBound prog fit prm.ty t else expectArg fit prm.ty t)
    pure (← passedLocs prog e os (argTurn prog callee (some prm) e == .late), ← mark)
  | none =>
    if prm.conv == .mutable then
      unless built do
        if let some m ← lateMutArg prog fit prm.ty e (check true) rest then return m
      mutableTransfer
      deferMatch? rest typing (throw (if built then fit.misfit (temporaryPassedMut callee)
        else notPlaceError prog fit callee e))
    valueArg prog (if isCopyMaker callee then none else rest) e fit prm.ty (fun r => valueAt prog prm.ty e (check r)) (returnsRef prog e)
    let k ← mark
    pure (← if built then pure [] else lateLocs prog e, k)

/-- Checks the transfer `p^`, an argument passed to the parameter `prm`,
given `origin` and `indices`, the checks of the own origin of `p` and of
its indices: as a transfer of `p`, and passed `mut` as a value that cannot
change, as is a field of a value that a call gives (`fieldOfValue`). Its
match waits as `deferMatch?` says, when `rest` checks what comes after it: a
convention that takes no value and a `mut` parameter come before `p` is
checked, and wait for its own checks. `p` is read again once every operand is
checked, as Mojo moves it last: a later operand that uses it up, such as a
getter that takes the same key `var`, leaves it uninitialized (#1582). -/
def passTransferArg (prog : Program) (fit : Fit) (callee : Name) (prm : Param) (p : Place)
    (origin indices : CheckM Unit) (rest : Option (CheckError → CheckM Unit)) :
    CheckM (List Place × Nat) := do
  let own := do origin; indices; discard (requireTransferable prog p)
  if prm.conv == .out then
    deferMatch? rest own (throw (CheckError.invalidConvention callee))
  if prm.conv == .mutable then do
    origin
    unless (← fieldOfValue prog p) || (← placeMutable p) do
      deferMatch? rest own (throw (CheckError.transferFromBorrowed p))
    deferMatch? rest own (throw (fit.misfit (temporaryPassedMut callee)))
  origin
  indices
  let t ← requireTransferable prog p
  deferMatch? rest (pure ()) (do expectArg fit prm.ty (← staticArg callee prm t))
  let k ← mark
  pure ([p], k)

end MojoGrimoire.Check
