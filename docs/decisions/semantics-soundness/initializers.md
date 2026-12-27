# Explicit initializer calls and bodies

This continues [the struct soundness proof](structs.md) for #34.

## Step 2b, part 2 — calling an explicit initializer

`evalInitializer` proves that a construction used as a value gives a
whole struct, assuming the initializer body is safe at smaller fuel
(`SafeInitializerBody`). This is the call part of `34-2b-body` on #34.
It changes neither `OpFunctions` nor the pinned fragments.

- The blank receiver occupies a new cell before argument evaluation.
  Mutable scalar arguments and forwarded borrows name earlier cells.
  Argument temporaries and new parameter cells lie after it.
- A safe body starts with the receiver's root pending. The other
  parameters have whole values and none shares the receiver's cell. On exit,
  no path in the receiver is pending. With the completed receiver in
  place of the blank, the remaining changes satisfy the usual
  `Confined` and `Borrowed` conditions. This lets cleanup clear owned
  scalar parameters and keeps borrowed structs intact.
- `callInitializer` proves the receiver whole for the read in
  `outResult`, before argument cleanup. The receiver shifts temporary
  indices by one and is itself no temporary (`madeBy_receiver`).
  `callEnd_temps` then preserves its cell for the second read in
  `evalCall`. Of the caller's original cells, only scalar cells of
  its variables may change.
- The body contract is about the body after `initReturns`. For bodies
  without a value return, even in a branch or loop, that is the original
  body (`initReturns_of_noValueReturn`).

`MojoGrimoireTest/Soundness/InitializerCall.lean` applies the theorem to
an initializer that assigns a Boolean field. Source tests check the
outputs `11 10` with a struct temporary and a mutable scalar, and
`23 56` with a recursive `return Box(self.m)`. A missing field on one
exit gives `uninitializedAtExit`. The body proof below discharges the
Boolean example through the general construction rule.

## Step 2b, part 3 — straight-line receiver writes

`safeSourceInitializerWrites` derives `SafeInitializerBody` from successful
source program validation for `InitializerWrites`. The grammar describes the
syntax, declared field paths and types. It leaves initialization at
each read and the completeness of the final receiver to validation.
`evalInitializerWrites` applies this result to `evalInitializer`, so
a caller needs no separate premise for the initializer body.

- `accepted_initializer_block` finds the selected initializer in the
  program order, or in the default order, and recovers distinct parameter
  names, the block and the reachable exit. `ReceiverFrame` keeps the
  constructing receiver last in the validation state and separate
  from all parameter cells at run time.
- The body writes declared fields of `self`, including nested fields.
  A scalar source is a literal, a scalar parameter (including `mut`)
  or a previously initialized field. The first write may also install
  a whole fieldwise construction from literals or scalar parameters.
  The empty receiver guarantees that this struct destination has no
  old parts to destroy. Subsequent scalar writes can replace and
  destroy a complete scalar.
- `InitializerWrites.run` follows each actual write and the corresponding
  `initPart` update. The exit rule leaves no pending receiver paths.
  Ordinary parameter cleanup skips the receiver itself.

`MojoGrimoireTest/Soundness/InitializerBody.lean` applies this proof to
`self.payload = Inner(x, 0)`, a nested sibling read and two more
assignments. The pinned compiler and the model print `535 3`. Both
reject reading the blank sibling first, and both reject filling the
two scalar slots without constructing `payload` as a whole.

## Step 2b, part 4 — scalar effects

`InitializerWrites` also admits assignment to a mutable scalar parameter.
With `OpFunctions`, `InitializerExpr` covers literals, scalar variables,
scalar fields of `self` and borrowed parameters, operators and nested
calls to ordinary functions. The grammar uses signatures and
field declarations. Validation supplies the initialization fact for the
exact path of each read, including a field under an operator. Passing a
field directly to a mutable parameter needs the field-write argument of
step S9. A call may borrow or copy a field, or mutate an ordinary scalar.

`ReceiverFrame.operands` keeps the receiver in the expression frame.
Removing it would lose the location of a field borrowed by a call.
In this frame, a binding outside the ordinary parameters represents the
receiver, with a whole value at each initialized path. In ordinary frames
such bindings remain references. In an initializer, `CallVars` allows
ordinary operands and borrows with read-only roots. It excludes direct
mutable field arguments.
`evalScalarTyped` then supplies the value and `Overwrites` through each
assignment. The receiver cell cannot hold a scalar, so even nested calls
that allocate or change a scalar parameter preserve it.

`InitializerEffects.lean` applies the body theorem with an empty `main`
and checks that the grammar excludes `bump(self.first)` with a mutable
parameter. In the separate source test `InitializerCall.lean`, `main`
calls `Pair(x)`. The pinned compiler and the model print `47 7` for two
calls of `bump(x)` around `x = x + 2`. Replacing the second call with
`mix(self.first, bump(x), self.first + 1)` gives `56 7`. Both reject
reading `self.last` there before its first assignment.

## Step 2b, part 5 — branches and loops

`InitializerWrites` now includes nested `if` and `while` blocks with the
same scalar sources in conditions as in assignments. A conditional can
start with the receiver empty. Both arms inherit that fact. After the
join and inside a loop, writes make no assumption that the receiver
remains empty. These blocks contain no local declarations or explicit
loop exits.

- `InitializerSource.checked` gives a result for every compatible input
  store. This separates validation of the two branches from execution
  of the selected one. A false condition can still change a mutable
  parameter.
- `ValidInitializer` relates the pending paths at the start of a block
  to the ones at its own end. The final completeness check belongs to
  the initializer exit. A branch keeps the pending paths of the arms that
  reach the join. `PendingWithin` records that each remaining marker was covered
  by one at entry. The argument handles splitting a marker when an
  assignment fills one part of a larger blank.
- A loop can run zero times. Its exit keeps the incoming pending paths,
  even if validation visits a changed head a second time. Since writes
  only remove or split markers, every completed iteration gives a
  receiver ready for the first test again. `execInitializerWhile`
  composes the effects of each test and body at decreasing fuel.
  `Check/InitializerControl.lean` characterizes the corresponding cases
  of validation without changing them.

`InitializerEffects.lean` applies the body theorem to a loop followed by
a branch, and to a branch that fills a missing field in both arms with
a loop nested in one. In `InitializerCall.lean`, the pinned compiler
and the model agree on `440 9` for repeated calls in the loop, `44 7`
after a false test that increments a parameter, and `44 55` when both
branches fill the field. Both reject reading that field after a write
in just one arm or only inside a loop.

## Step 2b, part 6 — returning early

The first proof covered a bare `return` at the end of a block and an
`if` with two returning arms in the same position. Part 10 below
allows further statements in both cases.

- `ValidInitializer` relates the final reachability flag to `fallsBlock`.
  Only reachable ends need a receiver frame. A branch with one returning
  arm keeps the frame of the other arm. When both arms return, no further
  execution reaches their join. A loop with a returning body can still
  exit at the first test. If validation checks a second iteration, both
  passes have the same syntactic reachability.
- `InitializerRuns` tracks a separate `InitializerExit` for returns. This
  preserves changes to scalar parameters, including changes made in a
  condition or an earlier iteration. `ReceiverFrame.complete` uses the
  actual exit test, either at the return or at fallthrough. Both paths
  use `InitializerPost.cleanup` to end the owned parameters while keeping
  the receiver complete. A return skips the cleanup at fallthrough.

`InitializerEffects.lean` applies the body theorem to two more accepted
bodies. The corresponding source tests in `InitializerCall.lean` agree
with the pinned compiler. Returning from a conditional before, inside
or after a loop gives `1 1`, `11 2` or `48 5`. Falling through gives
`44 4`. A negative input returns on the third iteration with `-11 2`.
When both arms inside the loop return, the five calls give `1 1`, `12 2`,
`22 2`, `49 4` and `-10 0`. Omitting the last field
before the first return is rejected on both sides.

## Step 2b, part 7 — replacing the receiver on return

`execInitializerReturn` proves both orders of `return e` from #709 and
#672 on the actual `initBody`, including a suffix that never runs. The
old receiver must be empty or whole. At smaller fuel the expression
must safely supply a whole struct, with any changes to earlier cells
limited to ordinary scalar parameters.

- A return independent of the receiver starts by dropping the old
  value if present. The expression runs with the receiver cleared.
- A return that reads the receiver evaluates the expression first.
  Its temporary `%init` is allocated after any cells the expression
  creates. Moving it to the cleared receiver leaves a blank that
  survives cleanup of the parameters. Cleanup then skips the temporary.
- `safeInitializerReplacement` gives `SafeInitializerBody` for an
  initializer that starts with a value return, given the expression
  property. Acceptance supplies distinct parameter names. The incoming
  receiver is empty, or already whole if the struct has no fields.

`InitializerCall.lean` applies the body rule to an accepted program that
returns a copy of a borrowed struct. A second proof copies the receiver
itself and exercises the temporary. With recursive calls before the
first write and after both writes, the pinned compiler and the model
print `23 56 78`. Adding a return between the two writes gives
`partiallyDestroyed "self"` in the model. The pinned compiler accepts
that variant, the provisional difference recorded in D-0003.

## Step 2b, part 8 — the old receiver at a replacement

`InitializerWrites` now admits a terminal return of a copy of `self`
or of a borrowed parameter of the same type. The block proof follows
`initBody` through branches and loops. `ValidInitializer.replace` uses
the actual assignment to `self` during validation to recover the value
check and the end check on the old receiver. `ReceiverFrame.copyReplacement`
supplies the value proof for both copy orders.

- Pending paths alone cannot distinguish an empty receiver from one
  with a single field filled after a branch. Carry `PartsLinked` and
  `ReceiverSafe` as well. If the record permits ending the receiver’s
  lifetime, the cell is empty or whole. After a field write, some
  held part contains the destination. A remaining uninitialized part
  could not contain that held part, so the pair would prevent ending
  the receiver. This is `assigned_complete`.
- At a branch join, permission to end the receiver implies permission
  on both incoming live arms by `mayEnd_join_left` and
  `mayEnd_join_right`. These need that nothing was moved out of the
  receiver, which its frame says (`ReceiverFrame.still`). The chosen arm
  need only meet its own obligation.
- Use the first joined loop head as the invariant. The incoming pending
  paths cover the body’s outgoing paths. When the head permits ending
  the receiver, `mayEnd_loop_right` shows the first pass already
  restores that permission. When it does not, use the second pass
  from that head. Its output needs only path readiness for the next
  iteration. A stable head needs no second pass. At exit,
  `mayEnd_loop_left` transports permission back to the head.

`InitializerCall.lean` checks the second visit to a loop whose first
pass writes a field after a conditional replacement. With another
field still blank, the next replacement fails. In the source test,
a branch leaves the receiver either empty or whole before a recursive
replacement. The pinned compiler and the model print `133 166 100`.
Leaving out the second field on the nonempty path is accepted by the
pin and rejected with `partiallyDestroyed "self"` by the model (D-0003).

## Step 2b, part 9 — recursive construction on return

`InitializerWrites.recur` covers an initializer returning another
construction of its own struct. The program must satisfy `OpFunctions`.
Each parameter after the receiver is a scalar or borrowed struct with a
non-temporary name. Arguments can forward borrowed structs or use
`InitializerExpr` to call ordinary functions and read initialized fields.
A mutable argument cannot be a field.

- `checkedInitializerRecur` obtains the initializer signature without the
  implicit receiver. The same argument checks as an ordinary call give
  `ArgsRun`, including distinct roots for mutable arguments.
- `ReceiverFrame.recursiveReplacement` uses that evidence directly when
  an argument reads the receiver. In the other order the old receiver
  has already been cleared. Its nested field slots remain available,
  with the root marked pending. `ArgsRun.withReceiver` transports argument
  safety to that frame because no argument reads the receiver, even
  inside a call, and no local reference can hide a read.
- `evalInitializer` now takes either kind of scalar frame, including a
  caller still constructing its own receiver. `safeInitializerWrites`
  supplies safety for the selected initializer itself by induction on
  fuel. This does not require the recursion to terminate.

`InitializerRecursion.lean` in the soundness tests applies the body
theorem to the `Box` initializer from the source test in
`InitializerCall.lean`. The proof uses an empty `main` to isolate the
body. The source test constructs three boxes, using the integration
from part 11.
The initializer returns `Box(n + 1)` before any write, returns
`Box(self.m)` after both writes, or returns `Box(n + 1)` after both
writes. The pin and model print `23 56 78`.

## Step 2b, part 10 — statements after returns

`InitializerWrites` admits further statements of the same grammar after
a bare return, a copy or recursive construction returned as a value, or
an `if` whose arms both return. The grammar still limits fieldwise
construction to the first write to an empty receiver. The other rules
for expressions and assignments are unchanged.

- `Untouched.SameVars` preserves reachability along with variable records
  through plain expressions. A direct assignment can change the records,
  but `checkAssign_live` shows that it preserves reachability.
- `InitializerWrites.staysDead` proves that validating such a block from
  an unreachable state leaves it unreachable. A conditional joins two
  unreachable arms. A loop with no explicit loop exits preserves the
  condition’s reachability on either validation pass.
- Neither `ValidInitializer.branch` nor the return cases require an
  execution frame for these statements. The actual return still has to
  satisfy its exit or replacement checks before control leaves the body.

`InitializerEffects.lean` applies the body theorem to an assignment to
a mutable parameter after a bare return and another after both arms
return. In the corresponding source test in `InitializerCall.lean` the
pin and model print `44 4` and `56 6`. Both reject assigning `True` to
the integer parameter even in the unreachable code. The recursive
`Box` example still prints `23 56 78` with unreachable field writes after
a value return and after two returning arms.

## Step 2b, part 11 — construction in ordinary functions

`runOpFunctions` covers an explicit constructor as an argument in the
shared grammar, including calls in `main`. This completes `34-2b-body`
on #34. The [first widening](structs.md#first-widening--forwarding-borrows-and-calling-initializers)
brings explicit construction into `StructFunctions` too.

- **Syntax.** `constructs` tests `initializerEligible` only for an
  explicit initializer selected by a construction. An unused initializer
  imposes no new condition. The struct must be passed by reference.
  `initializerEligible_writes` gives the `InitializerWrites` derivation
  from syntax, with no safety or acceptance premise on membership in
  `OpFunctions`. A source can construct a struct field from scalar atoms
  on the first write. A value return can copy the receiver or a borrowed
  parameter of the same type.
- **Arguments.** `borrowParams` drops `out self`. `opActuals` admits a
  borrowed struct or one of its struct fields exactly at a read-only
  struct parameter. A list element cannot supply a mutable argument.
  `constructSig` gives the selected signature and `sigCallReads` checks
  the arguments, including distinct roots for mutable variables.
  `ScalarTypedAs.initializer` records those facts for execution.
- **Execution.** `opSafeCalls` proves the ordinary and initializer
  contracts together by induction on fuel. The successor step uses
  `safeInitializerWrites` with call safety at the predecessor. At a
  construction site, `initializerRuns` applies `evalInitializer` with
  the checked arguments and that body contract. Both it and the
  fieldwise case use `structRuns_of_call` for results and operands.

`StructParams.lean` checks acceptance, shared membership, unchanged
elaboration and execution. Replacing the receiver recursively after
changing a mutable integer prints `43 4`. An initializer and a function
calling each other print `4`. Forwarding the same field on either side
of a mutable integer prints `39`. Passing that integer twice to mutable
parameters is rejected.

A mutable list element still lies outside the grammar and prints
`43 4`. The pin and model agree on each case. `InitializerCall.lean`
checks membership for nested fields, effects, replacement returns and
unreachable statements, including a partial-receiver join rejected by
validation.

## Step 2b, part 12 — reads and forwarding inside initializers

`initializerPlaces` lists the receiver and the borrowed struct parameters.
An initializer may combine their scalar fields with calls and arithmetic.
`ReceiverFrame.readOnlyRoot` supplies the read-only guarantee for each
borrowed root. Reads from `self` still use the initialization proof for
that path. Ordinary calls and recursive returns can forward a borrowed
parameter or a struct field of one to a read-only parameter.
`initializerForward` checks the parameter at that position. No field
supplies a mutable argument.

In `StructParams.lean`, `borrowedReads` uses `left.n + n` followed by
`self.count + right.n`, printing `915`. The same two borrows survive an
ordinary call and a recursive return with a mutable integer. The pin and
model print `2127` when the old receiver can be cleared before evaluating
arguments and `2136` when the last argument reads its field. Borrowing
the receiver itself in `inspect(self)` after filling it prints `915` in
both and remains outside this grammar. Forwarding `left.seed` to a
parameter of type `Seed` also works inside the initializer. Substituting
`left` of type `Packet` meets the syntax rules but fails validation in
both implementations.
