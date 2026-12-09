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
  no change, the scalar its path leads to (`fieldRead_run`, `fieldRuns`).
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
