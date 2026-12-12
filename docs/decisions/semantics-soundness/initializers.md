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
With ordinary scalar parameters and `OpFunctions`, `InitializerExpr` covers
literals, variables other than `self`, scalar fields of `self`, operators
and nested calls to ordinary functions. The grammar uses signatures and
field declarations. Validation supplies the initialization fact for the
exact path of each read, including a field under an operator. Passing a
field directly to a mutable parameter needs the field-write argument of
step S9. A call may borrow or copy a field, or mutate an ordinary scalar.

`ReceiverFrame.operands` keeps the receiver in the expression frame.
Removing it would lose the location of a field borrowed by a call.
In this frame, a binding outside the ordinary parameters represents the
receiver, with a whole value at each initialized path. In ordinary frames
such bindings remain references. `CallVars` allows the receiver when all
arguments are ordinary operands with no direct mutable field argument.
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

On #34, `34-2b-body` still needs control flow, both orders of `return e`
and the old receiver’s lifetime under #709, then integration with the
shared grammar. Keep the grammar syntax-only. Derive the `.effect`
evidence from `OpFunctions` and use the smaller-fuel call hypothesis of
`safeInitializerWrites` inside the call induction. No pinned fragment
has changed.
