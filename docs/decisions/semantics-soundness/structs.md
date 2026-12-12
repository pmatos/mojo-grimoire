# Structs, copies and moves

Issue #34 widens the proved fragment to structs: construction through
`__init__` with `out self`, field reads and writes, methods, `.copy()`,
implicit copies of `ImplicitlyCopyable` structs, transfer with `^`, and
moving a field out and assigning it again. Destructors stay outside until
#35. The work lands as a sequence of PRs, planned on #34. This page
records what each PR proves.

## Step 1: struct declarations beside scalar functions

`ScalarFunctions` now admits a program that declares structs, beside its
scalar functions, and `soundScalarFunctions` still proves
`SoundOnSource ScalarFunctions`. The fragment requires:

- that no struct declares a destructor (`declaresDestructor`), neither
  `__deinit__` nor `__del__`. No proof needs this, since no destructor
  runs; it keeps destructors outside #34, as the issue sets;
- that elaboration leaves each struct as it is
  (`elabStruct prog sd = sd`). Its initializer and methods never run in
  this step, so their bodies need nothing else;
- that no call of a function body runs code of a struct (`blockFree`;
  the predicates speak of the scalar grammar's calls only).
  A call runs code of a struct when it names the struct, which constructs
  it, or names `S.m` for a struct `S` of the program, which inference
  makes for an operator, a `__bool__` test or a subscript
  (`structFree`, `callsFree`, `stmtFree`).

So the program never makes a struct value. Its struct declarations are
still checked, with their initializers and methods, and acceptance must
succeed for the theorem to apply.

The proofs of #33 assumed a program with no structs. They now use what
each call gives instead:

- A call that runs no code of a struct names no struct
  (`findStruct_free`) and no method of one (`methodStruct_free`), so its
  signature is that of a function of the program (`callSig_ok`,
  `callSig_error`, `OpFunctions.signature`), and it reads no getter
  late (`lateGetter_free`, `lateCall_free`).
- The struct test around `and`, `or` and `not` tests no operand whose
  calls run no code of a struct (`boolTest_free`, `testOperand_none`), and
  the interpreter copies no such operand into a `var self`
  (`copiedTest_free`).
- The typing of a call records that its callee runs no code of a struct
  (`ScalarCallee.free`; `ScalarTypedAs.len` for `len`), so the run reads
  the fact from the derivation (`lateCall_typed`, `copiedTest_typed`).
- The checker's lemmas for expressions and statements take the fact from
  the grammar of the code they check: every call in it runs no code of a
  struct, or is a construction (`opExpr`, `opArg`, `opStmt`).
- Elaboration leaves the functions as they are, and the fragment leaves
  the structs, so the whole program is its own elaboration. This is
  proved of a wider fragment, `OpFunctions`, which admits the same
  structs (`elabFun_struct`, `elabProgram_struct`).

`MojoGrimoireTest/Soundness/StructDecls.lean` holds programs with
initializers, `read` and `mut` methods, `@fieldwise_init` structs, nested
fields, a `TrivialRegisterPassable` struct, and a function named like a
method. Each is covered and its output is the compiler's. Three accepted
programs are not covered: one that constructs a struct, one with a
`__deinit__`, and one whose method gains a drop from elaboration.

## What elaboration inserts for struct values

`needsDrop` holds of every struct type, so elaboration drops each struct
value that an owned slot holds at its last use. The probes of step 1 found:

- `drop p` after the statement that last uses a local `p`;
- `withDrops` inside an expression, as in `print(p.sum())`, where `p`
  dies once the call is done;
- nothing for a value moved with `^`: its new owner destroys it, and the
  interpreter destroys an owned `var` parameter when the function returns;
- nothing for a temporary passed to a `read` parameter: the interpreter
  destroys it after the call.

So the steps that construct values come first on programs that
elaboration leaves as they are, and inserted drops come in a step of
their own.

## Step 2a, part 1: the proof takes `read` struct parameters

The proof behind `soundListFunctions`, `soundScalarFunctions` and
`soundScalarMain` now covers functions that take `read` parameters of a
struct type, read their `Int` and `Bool` fields, and pass constructions
of `@fieldwise_init` structs as arguments. Those three theorems keep their
statements. The shared proof ranges over one internal grammar, which is
not pinned: `opExpr`, `opArg`, `opStmt` and the fragment `OpFunctions`.
The public fragment uses its own grammar and a proved inclusion into
the internal grammar, which can gain new forms independently.

- **Values.** A whole value of a type is an `Int`, a `Bool`, or a struct of
  the program with each declared field, in order, whole (`WholeValue`).
  In a program with no destructor, destroying one changes nothing
  (`destroyWhole`, `destroyTemp`). Only those two proofs rely on the
  program having no destructor; the others pass that fact on.
- **Frames.** A struct parameter is a `read` variable whose cell holds a
  whole value of its type (`StructCell`, `ScalarFrame`). Binding gives it
  the cell of a temporary that the call made (`bindParams_scalar`,
  `ParamCells`).
- **Field reads.** A scalar operand may be a part of a cell at a path of
  fields (`OperandAt.loc`). A read `p.f.g` of a struct parameter reads, with
  no change, the scalar its path leads to (`fieldRuns`).
- **Constructions.** A construction evaluates its arguments left to right
  and gives a whole value of its struct (`evalConstruct`, `constructRuns`).
  As the argument of a `read` struct parameter, it goes into a temporary
  past every cell of the caller (`prepareArg_struct`, `evalArgs_typed`).
  The call destroys the temporary once the callee returns
  (`callEnd_temps`), so the caller's cells change only where its variables
  are passed `mut` (`callFun_mut`), each from a scalar to another of its
  type.
- **Validation.** The grammar admits field reads and constructions
  (`opExpr`, `opArg`, `opStmt`). Validation types a field read by
  the struct declarations and rejects it passed `mut` (`fieldUse`,
  `fieldNotMutable`). It checks a construction against the fieldwise
  initializer, which takes each field `var` (`constructSig`,
  `sigCallReads`). A place passed to a call has the type `Int` or `Bool`,
  so no place goes to a struct parameter (`PassedShapes.of_typed`).
- **Elaboration.** These programs are their own elaboration
  (`elabExpr_field`, `elabProgram_struct_source`).

The proofs that this part adds or rewrites reach the checker only through
the lemmas of `Check/EnvCases.lean`, `Check/PlaceCases.lean`,
`Check/ArgCases.lean` and `Check/CallCases.lean` (ADR-2026-12-04-1042).

## Step 2a, part 2: the public fragment

`soundStructFunctions` proves `SoundOnSource StructFunctions`. An accepted
source program in the fragment has an allowed outcome at every fuel when
its single elaboration runs. The proof uses `StructFunctions.ops` to apply
`runOpFunctions` from the first part.

The fragment admits fieldwise constructions as call arguments, including
a construction inside another construction. A function can take a
non-register-passable struct as a `read` parameter and read its `Int` or
`Bool` fields, including nested fields. Every use of the parameter names a
scalar field. Passing an existing struct parameter on belongs to step 2c,
and construction through an explicit initializer belongs to step 2b.
List declarations retain the list-local grammar. A field can supply a
scalar local used in a list literal. A field read directly in the literal,
as in `[p.count]`, requires the later integration of lists and structs.

`MojoGrimoireTest/Soundness/StructParams.lean` checks the pinned compiler's
results for field reads, nested constructions, left-to-right argument
evaluation and the two invalid arguments. It also checks accepted programs
outside the fragment that forward an existing borrow, use an explicit
initializer, pass a struct by value or read a field directly in a list
literal. The fragment registry makes
`StructFunctions` available to the conformance coverage count.

## Step 2b, part 1: the receiver of an initializer

This part proves facts about the `out self` receiver of `__init__` while
its body builds it. It changes no fragment. The call proof in part 2
uses the facts at allocation, binding and return. The remaining work
in `34-2b-body` on #34 carries them through the body.

- **Values under construction.** `InitializerValue` and
  `InitializerFields` describe a receiver that is partly built. It keeps
  its struct's layout: each struct with fields inside it has a slot for
  each declared field, in order, even while the field is blank. A whole
  value is one (`WholeValue.initializerValue`).
- **Allocation and binding.** The blank receiver that a construction
  allocates is a value under construction in a new cell, and the old
  cells are spared (`allocateInitializer_of_check`); it holds nothing
  unless its struct has no fields. Binding it to `out self` reads
  nothing and changes no cell (`bindOutReceiver`, for the `bindParams`
  of #674).
- **Writes.** Writing a whole value at a declared field path, at any
  depth, keeps the receiver under construction and spares every part
  apart from the write (`InitializerValue.writeField_of_check`).
- **Uninitialized parts.** `ReceiverPathReady` relates the receiver to
  the checker's uninitialized parts of `self` (`VarState.uninit`): every
  blank slot at a declared field path lies at or below one of them. It
  holds of the blank receiver with `[[]]` (`ReceiverPathReady.blank`)
  and survives each write with the parts that `initPart` leaves
  (`ReceiverPathReady.write`, through `initPart_preserves_cover`, which
  shows that splitting a part above the write keeps every other blank
  covered). A field that the checker counts as initialized holds a whole
  value (`ReceiverPathReady.read`). Where a return passes the checker's
  exit tests at the end stage, no part is uninitialized, so the receiver
  is whole (`ReceiverPathReady.whole_of_exit`).

The facts are about values and paths, not statements, so they do not
assume a body without `return`. The human assigned `return e` in an
`__init__` to step 2b (ruling on #709). They cover only writes of whole
values. `34-2b-body` still needs a lemma for a statement that leaves a
blank in the receiver: the drop of the old `self` that `initReturns`
runs before it assigns `e` (`initStore`), and a move out of `self` or of
a field of it, which the checker records with `uninitialize`.

The new checker facts live in `Check/InitializerCases.lean` (field types
and distinct field names) and `Check/InitializerPaths.lean` (declared
paths and `initPart`). The soundness proofs reach the checker through
them and through `bindings_of_exit` of
`Check/ElaborationReceiverExit.lean` (ADR-2026-12-04-1042). The runtime
facts are in `Soundness/InitializerValue.lean` and
`Soundness/ReceiverPath.lean`.
`MojoGrimoireTest/Soundness/ReceiverPath.lean` writes `self.inner.first`
into a blank `Outer` and shows that `self.inner.second` stays blank and
exactly `inner.second` stays uninitialized.

## Step 2c, part 1: parameters at parts of cells

The shared frame now allows a callee to borrow a whole struct or one
of its fields. This change admits no new program.

- **Parts of cells.** A reference names the part of its cell that
  `partAt` reads (`Soundness/CallStore.lean`). `ParamCells.cells`,
  `Borrowed` and `CleanupBindings` now describe each borrowed parameter
  at that part. In `ScalarFrame.cells`, only a `read` struct parameter may
  be off the root, and then its cell holds a struct (`StructRoot`).
  Scalar and list variables stay at roots and may still be blank.
  `ScalarFrame.lookupAny` gives the part.
- **Struct cells stay whole.** `Confined.structs` and
  `Overwrites.keepsStruct` preserve every cell that holds a struct.
  Even when a parameter names just a field, the caller keeps the whole
  struct unchanged (`Confined.overwrites_bound`).
- **Owners.** Two bindings in one cell, neither a reference bound with
  `ref`, agree on ownership. Each is at a root or is a `read` parameter
  (`ScalarFrame.rootOrRead`, `ScalarFrame.owners`).

`MojoGrimoireTest/Soundness/SharedFrame.lean` binds two `read` parameters
to `o` and `o.inner` in one cell. The same overlap violates `ParamsApart`
if the first parameter is `mut`.

## Step 2c, part 2 — binding a borrowed struct

Once a call has located a struct argument, it can pass the whole
struct or one of its fields by reference (`ArgAt`). The lists of
mutable cells before and after the arguments are loaded (`placeLocs`
and `argLocs`) count only places passed to mutable parameters.
A repeated read-only argument therefore leaves the distinctness
requirement on mutable places intact.

`bindParams_scalar` binds a borrowed struct at its original path.
A temporary occupies a fresh cell beyond every variable of the caller,
so it cannot coincide with a forwarded borrow. A mutable scalar needs
a scalar cell, which cannot hold the borrowed struct. Thus overlap is
possible only between read-only parameters. The call preserves the
entire struct cell, including fields outside the borrow (`callFun_mut`).

In `MojoGrimoireTest/Soundness/SharedFrame.lean`, `bindRepeatedField`
applies the binding theorem to two occurrences of `o.inner` and checks
the exact environment and unchanged store.

## Step 2c, part 3 — forwarding in the shared proof

The shared grammar `OpFunctions` covers forwarding a read-only struct
parameter in `f(p)` and `f(p, p)`, and forwarding a struct field in
`f(o.inner)`. The pinned `StructFunctions` fragment stays unchanged.

- **Arguments.** `opActuals` admits a forwarded place only at a read-only
  struct parameter of a function. Neither a fieldwise constructor nor a
  built-in takes such an argument. In particular, forwarding does not
  turn a borrowed struct into a scalar expression or an owned value.
- **Validation.** `checkForwarded` types the place through its fields
  and checks that the receiving parameter has the same type.
  The mutable arguments form an ordered sublist of all locations passed
  (`scalarLocationArgs`). Even with read-only places between them,
  `exclusiveMut` gives distinct roots for the mutable arguments.
- **Execution.** `prepareArg_forward` appends the field steps to the
  original borrow. A call can pass that borrow on again, keeping its
  path and allocating no temporary. A construction still needs one.

`MojoGrimoireTest/Soundness/StructParams.lean` checks source acceptance,
unchanged elaboration and the outputs `21 16` and `54` recorded from the
pinned compiler. The second program uses one mutable scalar between two
borrows of the same field. Negative cases cover a mismatched struct type,
passing a read-only parameter as mutable, and passing one mutable scalar
twice with a read-only borrow between the two occurrences.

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
With ordinary scalar parameters and `OpFunctions`, `ReceiverFree` covers
literals, variables other than `self`, operators and nested calls to
ordinary functions with scalar parameters. Validation derives their
typing with `self` still present. `CallVars` records what the shared
argument rules need about aliases, allowing a constructing receiver.
Removing its binding preserves the typing and gives the same evaluation.
`evalScalarTyped` then supplies the value and `Overwrites` through each
assignment, even if a call allocates or changes a parameter.

`InitializerEffects.lean` applies the body theorem with an empty `main`.
In the separate source test `InitializerCall.lean`, `main` calls `Pair(x)`.
The pinned compiler and the model print `47 7` for two calls of `bump(x)`
around `x = x + 2`. For integration, keep the grammar syntax-only. Derive
the `.effect` evidence from `OpFunctions` and use the smaller-fuel call
hypothesis of `safeInitializerWrites` inside the call induction.

On #34, `34-2b-body` still needs calls on receiver fields, control flow,
both orders of `return e` and the old receiver’s lifetime under #709,
then integration with the shared grammar. No pinned fragment has changed.
