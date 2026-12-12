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

The original fragment, now called `StructFunctions.fieldwise`, admits
fieldwise constructions as call arguments, including a construction
inside another construction. A function can take a non-register-passable
struct as a `read` parameter and read its `Int` or `Bool` fields,
including nested fields. Every use of the parameter names a scalar field.
The [first widening](#first-widening--forwarding-borrows-and-calling-initializers)
also covers forwarding a parameter and explicit initialization.

List declarations retain the list-local grammar. A field can supply a
scalar local used in a list literal. A field read directly in the literal,
as in `[p.count]`, requires the later integration of lists and structs.

`MojoGrimoireTest/Soundness/StructParams.lean` checks the pinned compiler's
results for field reads, nested constructions, left-to-right argument
evaluation and the two invalid arguments. It also checks accepted programs
outside the original fragment that forward an existing borrow, use an
explicit initializer, pass a struct by value or read a field directly
in a list literal.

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
values. [Parts 7 and 8](initializers.md#step-2b-part-7--replacing-the-receiver-on-return)
handle the drop of the old `self` that `initReturns` runs before it
assigns `e` (`initStore`). A move out of `self` or of one of its fields
still needs a separate argument for the blank left behind, which the
checker records with `uninitialize`.

The new checker facts live in `Check/InitializerCases.lean` (field types
and distinct field names) and `Check/InitializerPaths.lean` (declared
paths and `initPart`). The soundness proofs reach the checker through
them and through `bindings_of_exit` of
`Check/ElaborationReceiverExit.lean` (ADR-2026-12-04-1042). The runtime
relations live in `Soundness/ReceiverShape.lean`, with proofs in
`Soundness/InitializerValue.lean` and `Soundness/ReceiverPath.lean`.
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
- **Read-only borrows.** With no mutable field paths, even when a
  parameter names just a field the whole struct stays unchanged
  (`ConfinedTo.overwrites_bound`, `StructChange.unchanged`).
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
`f(o.inner)`. The first widening below uses that proof.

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

The shared proof also covers [construction by explicit initializers](initializers.md#step-2b-part-11--construction-in-ordinary-functions), including forwarding to a read-only struct parameter after `out self`.

## First widening — forwarding borrows and calling initializers

`StructFunctions` is the alias of `StructFunctions.v1` approved in #1093.
`soundStructFunctions : SoundOnSource StructFunctions` follows directly
from `soundStructFunctionsV1`. An accepted source program in the fragment
has an allowed outcome at every fuel when its single elaboration runs.

Before the switch, `StructFunctions.v1.contains` proved inclusion of the
original fragment (#1091). The pinned statement now holds by definition.
`StructFunctions.fieldwise.included` keeps the original proof that every
fieldwise program belongs to the public fragment, even before validation.
The [fragment registry](../../../lean/MojoGrimoireTest/Soundness/Fragments.lean)
counts the original grammar, the public name and the version separately.

A call can forward an existing read-only struct parameter or a struct
field of one to a read-only struct parameter. It can also construct a
struct argument with an explicit initializer. For example, in
`Box(p.seed, x, p.seed)` the two borrows can name the same field on either
side of a mutable integer. The initializer can read the borrowed fields
and pass a borrow on again.

- `StructInitializerV1` gives the public grammar of initializer bodies.
  It includes writes to the receiver and mutable scalar parameters,
  scalar calls, branches, loops, bare returns and recursive construction
  on return. A recursive call can read a field of the old receiver.
  Forwarding the receiver, declaring locals inside the initializer and
  returning a copy remain outside this grammar.
- `StructFunctionsV1` matches forwarded arguments to parameters by
  position. It keeps the original list and statement rules. Neither
  version admits method calls on struct values or by-value struct
  parameters in ordinary functions. Validation still decides argument
  types, exclusivity and initialization.
- `StructFunctionsV1Proof` proves `StructFunctions.v1.ops` and applies
  `runOpFunctions`. The public grammar is independent of `OpFunctions`.
  It keeps the original condition that elaboration leave each struct
  unchanged. The definition of `elabStruct` remains unpinned.

`StructParams.lean` checks the widened fragment against the original on
accepted source examples, including `forwardBorrow` (prints `7`), `userInitializer`
(prints `8`) and `borrowedReads` (prints `915`). In `receiverBorrow`,
passing the complete receiver to `inspect` also prints `915`, but neither
version covers it. `InitializerCall.lean` checks nested writes and both
orders of replacement, with and without a suffix after a return.

## Step 3a, part 1 — writing through a borrow

`WholeValue.writeField` proves that `writeRef` succeeds at a declared
field path through a struct borrow. The borrow can start anywhere in a
struct cell. Only its part needs to be whole. `FieldWrite` records the
exact update to that part, the whole result, the struct at the cell root
and `Spares` for all parts disjoint from the destination. When a caller
passes `p.left` as `q`, `FieldWrite.enclosing` turns a write to `q.a`
into a write to `p.left.a` if `p` was whole.

`assignStructField` applies the result to assignment through a parameter.
The right-hand side may change the store. Its result must be whole at
the declared type and the borrow must still be whole after evaluation.
In a program without destructors, destroying the old field after the
write changes no further cell.

`MojoGrimoireTest/Soundness/StructWrite.lean` applies the proof twice to
a pair with a blank sibling outside the borrow. Source tests agree with
the pin on `6 12 13 4` for disjoint mutable arguments and `4 20 13 4`
when a nested pair is forwarded and assigned through. Both reject
passing the same field twice mutably or a temporary to a mutable parameter.

## Step 3a, part 2 — field effects at return

`OverwritesAt` and `ConfinedTo` take a list of permitted references.
A binding alone cannot distinguish a read-only parameter from a mutable
one. `Overwrites` and `Confined` use the empty list, so initializer
expressions still preserve the receiver and calls preserve struct
temporaries exactly.

`FieldWrite.overwrites` establishes this relation for one write.
`ConfinedTo.overwrites_bound` carries it back to the caller. In an
accepted program every whole part keeps its type. Disjoint paths
keep their contents. The same test file composes sibling writes,
replaces a nested pair, transports a delayed operand and a forwarded
borrow, and rules out the wrong sibling as authorization.

Step 3a still needs mutable parameter bindings, exclusivity and the
shared grammar. The public fragment is unchanged.
