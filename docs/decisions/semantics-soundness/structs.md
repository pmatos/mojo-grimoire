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
  `callSig_error`, `StructFunctions.signature`), and it reads no getter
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
  struct, or is a construction (`fieldExpr`, `fieldArg`, `structStmt`).
- Elaboration leaves the functions as they are, and the fragment leaves
  the structs, so the whole program is its own elaboration. This is
  proved of a wider fragment, `StructFunctions`, which admits the same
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
