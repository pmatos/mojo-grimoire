# Programs of scalar functions

Theorem `soundScalarFunctions` proves `SoundOnSource ScalarFunctions`,
the first two steps of #33. The fragment has no structs and any number of
functions, under any names and in any declaration order, each taking no
parameters, returning `None`, with no origin and a body in the scalar
grammar of [the scalar fragment](scalar-main.md). Acceptance requires one
of them to be `main`. A body may call any of them with no arguments, as a
statement, itself included (`f()`, `Stmt.expr (.call f [])`), so mutual
and unbounded recursion are in the fragment. `runScalarFunctions` allows
every interpreter stack depth as well as every amount of fuel, and
`soundScalarMain` follows from it (`ScalarMain.functions`).

Acceptance runs the flow check of every declared function, whatever the
recorded declaration order, and declares the `main` that a run looks up
(`accepted_fun_block`, `accepted_main`). Each body is checked from the
frame of its parameters (`funStart`), in the ordinary pass that
acceptance always runs. Elaborating a parameterless function with a
scalar source body changes nothing, whatever its name, call statements
included: its source declarations own no slot that needs a drop, and a
call with no arguments has no operand to destroy (`elabFun_scalar`,
`elabProgram_scalar_source`). The tests in
`MojoGrimoireTest/Soundness/Calls.lean` check this on parsed programs
with branches, loops, self and mutual recursion.

## Calls

The statement results quantify over every fuel, so a callee's safety has
to come from smaller fuel. `RunsStmt`, `RunsBlock` and `RunsScope` assume
`SafeCalls prog fuel`: every function of the program, run from no
variables at any fuel below the statement's, gives back nothing and keeps
every cell of its caller (`Extends`), or runs out of fuel or stack.
`scalarBodyRuns` proves a body safe at a fuel from `SafeCalls` at that
fuel, and `scalarSafeCalls` closes the loop by induction on fuel. A run
that never returns ends in `outOfFuel`, which the statement allows.

A call keeps the caller's cells because every statement is `Confined`: it
changes no cell of the store it starts from that its starting variables
do not name, and the variables it adds live in new cells. `ScopePost`
carries this fact. A body starts with no variables, so it and its exit
cleanup (`destroyOwnedScalar`) leave every older cell as it was, and the
caller's `ScalarFrame` survives the call (`RunsStmt.call`).

On the checker side, the zero-argument call is read-only in the flow
phase (`checkedScalarCall`): no argument to check, recheck or change,
`instCall` records nothing outside the instantiation phase, and a callee
with no origin points into no temporary. Success gives the callee
(`callSig_ok`, `findCallee_mem`). An undeclared name, `len()`, `range()`
and a method name of a missing struct are rejected, so the interpreter's
builtin arms are never reached.

The general call lemma `callFun_of_body` covers any function, arguments,
cleanup and start environment. `runMain_of_body` is its instance for
`main`, and `evalCall_none` its instance for a call statement.

`return`, results, calls in expressions, parameters by convention,
argument exclusivity and operand order remain in #33.
