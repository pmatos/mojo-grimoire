import VersoManual
import MojoGrimoire.Interp.Eval
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Eval`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Evaluation: readable blocks" =>

:::moduleDocs
:::

The big-step evaluation of programs whose destruction is explicit.

Evaluation goes left to right, as in Mojo: operands, arguments, list
elements and printed values in order; `MojoGrimoire.Interp.Operand` says
when each is read. A literal of type `Int`, `[e]`, is the value of `e`,
read into a temporary when passed `ref`. An integer literal expression
keeps its exact value (`Value.intLit`) and narrows to an `Int`
(`Value.narrow`) at a declaration, an argument, a result, a printed value,
a list element, a struct field, an index or a range argument, and beside an
`Int` operand of an arithmetic or comparison; a comparison of two literal
expressions is exact. A method callee `S.m` runs the
method `m` of `S` on its receiver, the first argument; `and` and
`or` give the operand that decides (`evalLogic`), and `not` and `truth`
destroy a temporary once they test it (`testedResult`). Every
function takes fuel, which each step spends: a run that spends it all
stops with `outOfFuel`, so every run ends, as does one whose calls nest
too deep (`nested`). The standard library's
`range` gives a value without visiting any elements. A loop takes
one element at a time. A list construction takes all the elements
within the available fuel. The standard library's `print` writes its
arguments and gives `None`.

A strict read or destruction requires an initialized value. Conditional
cleanup of an owned slot, by a guarded drop, at return or on assignment,
skips a completely empty slot. A subscript read late that is a temporary
origin argument fills the hidden variable it has when it is
read, and the call's cleanup destroys the hidden variables it made last
made first, by their numbers. When values are destroyed is in `MojoGrimoire.Interp.Machine`.

:::readable MojoGrimoire.Interp.destroy MojoGrimoire.Interp.runBody MojoGrimoire.Interp.destroyOwned MojoGrimoire.Interp.placeRef MojoGrimoire.Interp.evalExpr MojoGrimoire.Interp.evalResult MojoGrimoire.Interp.dropAll MojoGrimoire.Interp.evalOperand MojoGrimoire.Interp.loadOperand MojoGrimoire.Interp.loadGetter MojoGrimoire.Interp.loadArgs MojoGrimoire.Interp.loadArg MojoGrimoire.Interp.evalLogic MojoGrimoire.Interp.evalArgs MojoGrimoire.Interp.callFun MojoGrimoire.Interp.evalCall MojoGrimoire.Interp.evalListArg MojoGrimoire.Interp.evalRef MojoGrimoire.Interp.execStmt MojoGrimoire.Interp.evalReturn MojoGrimoire.Interp.execWhile MojoGrimoire.Interp.execBlock MojoGrimoire.Interp.placeResult (pin := MojoGrimoire.Interp.builtinResult) (pin := MojoGrimoire.Interp.writingResult) (pin := MojoGrimoire.Interp.stringResult) (pin := MojoGrimoire.Interp.rangeCall) (pin := MojoGrimoire.Interp.advanceRange) (pin := MojoGrimoire.Interp.indexedRef) (pin := MojoGrimoire.Interp.placePart) (pin := MojoGrimoire.Interp.Result.location) (pin := MojoGrimoire.Interp.discardWith) (pin := MojoGrimoire.Interp.discardDeclWith) (pin := MojoGrimoire.Interp.Result.read) (pin := MojoGrimoire.Interp.lenOf) (pin := MojoGrimoire.Interp.rangeLength) (pin := MojoGrimoire.Interp.assignTo)
*Definition: evaluation.* Every function below takes fuel and spends one
unit at each step; with none left, the run stops with `outOfFuel`.

- *Destruction.* Destroying a value requires it to be initialized.
  Attempting to destroy an empty place again is stuck. Destruction of a
  partly built struct is also stuck (Appendix A). Destroying a struct
  with a `__deinit__` runs it on the value, and its explicit body destroys the fields. A struct
  without one has its fields destroyed in order, and a list its elements;
  other values need nothing.
- *Bodies.* A body runs from its parameters until it returns or ends.
  Either way, every value the function still owns is destroyed, in order
  of declaration, after the returned value is computed. A local moved out
  on one branch needs cleanup only on the branch that still owns it.
  A body, statement, expression or argument holds levels of the call-depth
  budget while it runs, as does destroying a value. Loop iterations
  (`execWhile`) and successive statements reuse the same levels.
  A `return`, a `break` and a `continue` give back the levels of the
  steps they leave.
  Preparing an owned argument spends the same operand fuel when it forwards
  an expression directly to the result evaluator. Converting its result
  into a pending copy uses the active argument frame. Each successive argument
  receives one fewer unit of fuel, and its depth levels are available to
  the next argument. The evaluator accumulates the arguments in reverse
  and restores their call order before loading them. The first test of a
  loop uses the fuel remaining on entry to the statement. Each subsequent
  iteration spends one further unit.
- *Strings.* A call of `String` reads its writable arguments as `print`
  does. It joins them without separators or a line break. A call of
  a String method takes the receiver first. Its argument locations
  stay live through the last argument. The conversion to `Int` may
  raise an error, in which case pending temporaries are released.
- *Comparison methods called by name.* The operand of a comparison method
  is read as a `read` parameter reads it: a transfer $`p\hat{}` borrows
  $`p`, and any other expression is evaluated to a value. The receiver
  is read once the operand is.
- *Places.* A place starts from a variable or a call. At this operand
  the call runs and supplies the returned location. A successful list
  search supplies fresh storage for its integer result. A field or a
  sequence element selects part of that location. A sequence index
  must fit the length, and the sole lane of an `Int` shares its location.
  A range subscript computes a number. A read or copy uses that value.
  Where a reference is required it points to a temporary.
  $`p\,\hat{}` names the reference of $`p`.
- *Expressions.* Literals are values, a quoted literal the String of its
  text, and $`[e]_{\mathsf{Int}}` is the value
  of $`e`; a place is read, a transfer takes its value out, leaving its
  blank behind, as does a move at a last use, and a built-in
  `.copy()` reads its initialized value
  including every element. Both forms of a built-in copy run the drops due
  before it, then read the value, then those due after it. `and` and `or`
  evaluate their right operand only when the left does not decide. On
  structs of the same type they give the operand that decides, which its
  `__bool__` tests as a call would pass it, by reference, or a copy to a
  `var self`: a place is copied, and a temporary is
  moved out when it decides and destroyed when it does not; so on
  two $`\mathsf{Int}`s, two Strings or two lists, which `truthOf` tests. A
  test of the left operand that inference made gives a `var self` a copy
  (`copiedTest`), and destroys a temporary once it is copied. What
  the left operand last uses dies once it is tested, after what the right
  one would have used when the left one decides. A subscript read late on
  the left is read at once, its getter called once, as one of a struct
  with no setter is. Appendix A records where Mojo calls the getter
  twice instead. These rules apply to the left operand in `logicWith`.
  `not` and $`\mathsf{truth}` read a place in place, and destroy
  a temporary operand once they test it (`testedResult`). `~x` inverts
  `x` directly. A struct's `not x` inverts its test result, as
  `MojoGrimoire.Interp.Invert` says.
  The operands of an operator, the elements of a list literal and the
  values printed are evaluated left to right, and those that are places,
  or calls that return a reference, are read after the last one is
  evaluated; so is a literal operand, whose elements are evaluated but
  which is built then, so its element places are read then, and so is a
  transfer, whose place moves then, after every other operand is read. A
  subscript of a struct that is read late (`lateGetter`)
  has its arguments evaluated then, and calls its getter, with its drops,
  when it is read. A marked element of an $`\mathsf{Int}` locates its base,
  or makes it an element read late when it is itself an element of an
  $`\mathsf{Int}` (`intElemBase`), and evaluates its index in its turn, and reads its index and the element,
  with its drops, when it is read (`loadElem`), ranked with the getters.
  An operator, a call, a construction and `print` call
  the getters of the subscripts read late among their operands, and
  build the literals, in operand order, before
  they read the others. The copies into `var` parameters and into
  struct fields of a `@fieldwise_init` construction (`copiedField`) are
  made in that pass too, and a reflected operator starts with its right operand
  (`loadFirst`, `loadPair`); a getter whose result the operation reads
  rather than copies leaves it to be read with the other operands
  (`stageWith`); if a getter raises, the values made for the
  operation are destroyed first (`loadPending`); a `var` or `deinit` argument and receiver that are
  transfers are moved last of all, after the other operands. The operand of
  a unary operator, `and` or `or` is read at once, and a list literal reads
  its elements in order when it is built. A literal of which a list or an
  array type is expected, as the value of a declaration, a typed discard, an assignment, one through
  a setter included (`assignedOperand`), or a `return`, not an operand nor the argument of a list's method, builds each literal among its elements, at any depth, in its
  turn (`standingOperand`): `[[x], bump(x)]` reads `x` before `bump`
  changes it.
  $`\mathsf{drops}(e; p^*; q^*; r^*)` evaluates $`e`, destroying the
  values in $`p^*` once a call's arguments are read, before it is made,
  those in $`q^*` once the callee returns, before the temporaries among
  the arguments are destroyed, and those in $`r^*` once $`e` is done,
  but the hidden variables among them made in a call's arguments, which
  die with its temporaries (`madeBy`); for
  an operation that is not a call, all three once it is done, in order. $`\mathsf{List}[u](e)` reads its argument as `len` reads its list, and
  is a list of the same elements: values are trees, so this copies each
  element; a temporary argument is destroyed first.
  $`\mathsf{List}[u](e^+)` with more arguments, which validation always
  rejects, gets stuck. $`\mathsf{range}(e^*)` evaluates its arguments
  as `read` arguments of type $`\mathsf{Int}`, read when the call is
  made. The end alone counts from 0. The step is 1 unless a third
  argument gives it. The call gives a range value. A list construction
  on that value, direct or stored, builds the list with the call's
  fuel. A loop copies the range into a private cursor and reads one
  element at the start of each iteration. The calls `iter(r)` and
  `r.__iter__()` take snapshots. The calls `next(r)` and `r.__next__()`
  take one element from the given range. Its getter reads the range
  after evaluating the index and leaves it unchanged. Its initializer
  makes a new range and its explicit destructor gives `None`.
- *Calls.* A struct with `__init__` is built in a location holding the
  struct with blank fields, passed as `out self`; a `@fieldwise_init` struct from its
  arguments. A function's arguments are evaluated left to right by their
  parameters' conventions, and those passed by value are read when the
  call is made; a `var` argument $`x\,\hat{}` is moved after that, once
  the arguments' late getters and the other operands are read, and a
  `read` or `ref` one borrows its place; the reference that a call returns is passed by reference
  to a `read`, `mut` or `ref` parameter, except a value used by value,
  such as an $`\mathsf{Int}`, passed `read`, which is read when the call is made, as
  it is for a `var` parameter, and a literal $`[e]_{\mathsf{Int}}` passed
  to any other parameter is $`e` passed by value, read when the call is
  made, into a temporary. A literal that supplies a returned reference
uses the same loading order and fills its hidden slot then. A literal
  argument is built when the arguments are read, with the copies into
  `var` parameters when it is passed to one, and a transfer argument
  moves its place then, after every other argument is read. A subscript
  read late is read when the
  call is made, by value or into a temporary; temporaries are
  destroyed after the call, once its caller has destroyed the values in
  $`q^*`, the last made first, with the hidden variables made in
  its arguments that die there (`madeBy`, `dropMade`). A temporary that the destruction of values names,
  $`\mathsf{temp}~x := e`, is not one of them: the value of $`e` is moved
  into the hidden variable $`x` (`fillTemp`), which is passed by
  reference and lives until the destruction of values drops it. `append` adds a
  value at the end of a list, `pop()` removes the last element and gives
  it back, failing with $`\mathsf{indexOutOfBounds}` on an empty list,
  `pop(i)` evaluates $`i`, then removes the element at the position $`i`
  names and gives it back, failing with $`\mathsf{indexOutOfBounds}` when
  $`i` is negative or past the last element, the other methods of a list
  run as the section on the methods of a list says, destroying what
  they take out, and then the temporaries that `resize`, `count` and
  `__contains__` read. Derived equality compares the borrowed operands
  field by field, stopping at the first difference. The function
  `len` gives the length of a list or an array, the remaining length
  of a range or 1 for an $`\mathsf{Int}`. It destroys its argument
  when that is neither a place nor a reference that a call returns. A
  list's $`\mathtt{\_\_init\_\_}` runs as `listInit` says, before the
  drops due before the call. A
  method takes its receiver from the first input, skipping a leading
  result. It gets that input by reference, or a copy for a `var self` and,
  when it is used by value, for a `read self`; a
  `var self` on $`q\,\hat{}` moves the value of $`q`, leaving its blank
  behind once the arguments' late getters and the other operands are
  read.
- *Calls of values.* A function used as a value is the value $`f`. A call
  of a value passes its callee, by value, as its first operand, and its
  arguments by the conventions of the callee's function type, as the
  section "Running a call of a value" says; the callee is a function of
  the program, which the call calls.
- *References.* A `ref` binding can name a temporary, such as a
  computed String, in which case the binding owns a new location.
  In other cases it gives a reference to a place or one returned
  by a call, as does a `return` in a function with an origin. Used as
  a value, such a call's result is read where a place would be. A call gives what it returns, a
  reference or a value, and any other expression its value.
- *Statements.* A declaration puts its value, or the blank of its type
  for none or one nothing reads, at a new location it owns (`declareWith`).
  The typed discard $`\_ : t = e` runs as $`\_ = e`, a
  literal built in its turn as for a declaration, and $`\_ : t` runs
  nothing; neither binds $`\_` (`discardDeclWith`). An assignment evaluates the indices of its place,
  outermost first, locating each element once its index is evaluated, so
  that an index out of bounds stops the run before the value is evaluated
  (`fixIndices`); then it evaluates the value, locates the element
  again, in the list as the value left it (Appendix A), writes it, and
  destroys the previous value if the place held one. Into the element of an $`\mathsf{Int}`,
  it locates the $`\mathsf{Int}`, evaluates the index as an operand, then
  the value, and reads both as the arguments of `__setitem__`, the value
  first, a getter in either called in its turn; then it checks the index
  against 1 (`assignTo`). An $`\mathsf{Int}` that is itself the element of
  an $`\mathsf{Int}` is read late into a temporary that takes the value and
  is stored back. Whether the base is an
  $`\mathsf{Int}` is decided from the place's static type, never from what
  its lists hold. An expression statement destroys a value
  result: the value a call returns dies once the values in $`q^*` die,
  before the call's temporaries, as the one it made last. A reference that
  a call returns is not destroyed: it belongs to the values it points
  into. A place, $`p\,\hat{}` included, is resolved without a copy
  or move. The discard $`\_ = e` does the same for a place and
  destroys any other value $`e` gives, leaving a returned reference
  intact (`discardWith`). In `r[i][0]` with a range `r`, both indices
  run. The discarded integer requires no storage.
  `print` writes its arguments separated by spaces (`writtenParts`). `if`,
  `while` and `for` run their blocks in scopes of their own, each iteration of a
  loop in one (`loopTest`). `break` and `continue` leave the body of the
  innermost loop: the first ends the loop, and the second goes on to its
  next test. `return x` of an owned
  variable takes it out, unless it is copied (`copiedVar`). In an
  initializer, `return e` destroys the value in `self` if it still holds
  one, evaluates `e`, and stores it in `self` (`initReturns`). `drop p` takes the value out of $`p` and destroys
  it. A second such destruction of the empty place is stuck.
  `dropIfPresent p` is `dropPresent`: it skips an empty $`p`.
A transfer to a `var` parameter named by the result origin, including
a `var self` receiver, uses the existing location. The callee owns
and releases its contents there, so a returned reference can name
that same place after a later assignment initializes it.
:::

```pins
MojoGrimoire.Interp.lenOf 11038914366313407296

MojoGrimoire.Interp.rangeLength 8375009348674040309

MojoGrimoire.Interp.advanceRange 14828517527612880232

MojoGrimoire.Interp.rangeCall 3638308517258886915

MojoGrimoire.Interp.builtinResult 8606421991260179253

MojoGrimoire.Interp.destroy 6941377872400432551

MojoGrimoire.Interp.runBody 18341437650491860049

MojoGrimoire.Interp.destroyOwned 1721220060323317868

MojoGrimoire.Interp.placeRef 15149888877026404661

MojoGrimoire.Interp.evalExpr 12149077526937538458

MojoGrimoire.Interp.evalResult 6766298523986222384

MojoGrimoire.Interp.dropAll 9043577239811554050

MojoGrimoire.Interp.evalOperand 2552487997445105945

MojoGrimoire.Interp.loadOperand 10765216107687199468

MojoGrimoire.Interp.loadGetter 8987323519955374800

MojoGrimoire.Interp.loadArgs 12070622380817695803

MojoGrimoire.Interp.loadArg 677847629329507819

MojoGrimoire.Interp.evalLogic 2450496550297424828

MojoGrimoire.Interp.evalArgs 17982720647138847531

MojoGrimoire.Interp.callFun 3517678620110813627

MojoGrimoire.Interp.evalCall 12249912884460943458

MojoGrimoire.Interp.evalListArg 17453919976538913537

MojoGrimoire.Interp.evalRef 14094966801435392324

MojoGrimoire.Interp.execStmt 11230722651136309875

MojoGrimoire.Interp.evalReturn 13754401406419248940

MojoGrimoire.Interp.execWhile 1588876001168448887

MojoGrimoire.Interp.execBlock 14385955130631604102

MojoGrimoire.Interp.indexedRef 6276700019461027258

MojoGrimoire.Interp.placeResult 4799282669864729407

MojoGrimoire.Interp.placePart 11611937876996807550

MojoGrimoire.Interp.Result.location 10963503869726161875

MojoGrimoire.Interp.discardWith 7055220406651027652

MojoGrimoire.Interp.discardDeclWith 121536540803847564

MojoGrimoire.Interp.Result.read 5244229365969528984

MojoGrimoire.Interp.writingResult 4021927022087822922

MojoGrimoire.Interp.stringResult 12162414944605218007

MojoGrimoire.Interp.assignTo 6772083850753377551
```
