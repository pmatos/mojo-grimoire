# Programs of scalar functions

Theorem `soundScalarFunctions` proves `SoundOnSource ScalarFunctions`,
the first three steps of #33. The fragment has no structs and any number
of functions, under any names and in any declaration order, each taking
no parameters, returning `None`, `Int` or `Bool`, with no origin and a
body in the scalar grammar of [the scalar fragment](scalar-main.md).
Acceptance requires one of them to be `main`. A body may call any of them
with no arguments, itself included, so mutual and unbounded recursion are
in the fragment. A call may be a statement that discards the result
(`f()`, `Stmt.expr (.call f [])`) or an expression (`.call f []`): an
operand of an arithmetic, comparison, negation or short-circuit operator,
an initializer, an assigned value, a condition, a printed value or a
returned value. A body may `return` with a scalar value
(`.ret (some e)`) or without one (`.ret none`), anywhere, in a branch or
a loop too. `runScalarFunctions` allows
every interpreter stack depth as well as every amount of fuel, and
`soundScalarMain` follows from it (`ScalarMain.functions`).

Acceptance runs the flow check of every declared function, whatever the
recorded declaration order, and declares the `main` that a run looks up
(`accepted_fun_block`, `accepted_main`). Each body is checked from the
frame of its parameters (`funStart`), in the ordinary pass that
acceptance always runs. Elaborating a parameterless function with a
scalar source body changes nothing, whatever its name and result, call
statements and returns included: its source declarations own no slot
that needs a drop, a call with no arguments has no operand to destroy,
a returned value is a variable moved out or an operation that keeps
no owned slot alive, and a call inside an expression gives back `None`,
an `Int` or a `Bool`, which needs no destruction, and no reference, so it
gets no temporary (`throughRef_scalar`, `elabExpr_scalar`,
`elabReturn_scalar`, `elabFun_scalar`, `elabProgram_scalar_source`).
Elaboration inserts no temporary and no drop. The tests in
`MojoGrimoireTest/Soundness/Calls.lean`,
`MojoGrimoireTest/Soundness/Returns.lean` and
`MojoGrimoireTest/Soundness/CallOperands.lean` check this on parsed
programs with branches, loops, early returns, self and mutual recursion,
and calls inside expressions. Their outputs match the reference compiler.

## Calls

The statement results quantify over every fuel, so a callee's safety has
to come from smaller fuel. `RunsStmt`, `RunsBlock` and `RunsScope` assume
`SafeCalls prog fuel`: every function of the program, run from no
variables at any fuel below the statement's, gives back a value of its
result type (`Returns`) and keeps every cell of its caller (`Extends`),
or runs out of fuel or stack.
`scalarBodyRuns` proves a body safe at a fuel from `SafeCalls` at that
fuel, and `scalarSafeCalls` closes the loop by induction on fuel. A run
that never returns ends in `outOfFuel`, which the statement allows.

A call keeps the caller's cells because every statement is `Confined`: it
changes no cell of the store it starts from that its starting variables
do not name, and the variables it adds live in new cells. `ScopePost`
carries this fact. A body starts with no variables, so it and its exit
cleanup (`destroyOwnedScalar` at the end of the body,
`destroyOwnedBindings` on a `return`) leave every older cell as it was,
and the caller's `ScalarFrame` survives the call (`RunsStmt.call`).

On the checker side, the zero-argument call is read-only in the flow
and type phases, wherever it appears and however its value is used
(`checkedCallOperand`): no argument to check, recheck or change,
`instCall` records nothing outside the instantiation phase, and a callee
with no origin returns no reference, so the operand-order checks find no
place in it (`lateLocs_call`). Success gives the callee (`ScalarCallee`)
and types the call at its result type. A local of type `Int` or `Bool`
cannot be called, so a local named like the function hides it and the
call is rejected (`rejectCalledVar_unbound`). An undeclared name,
`len()`, `range()` and a method name of a missing struct are rejected,
so the interpreter's builtin arms are never reached. A call statement
checks the call as an expression (`checkedScalarCall`).

The general call lemma `callFun_of_body` covers any function, arguments,
cleanup and start environment. `runMain_of_body` is its instance for
`main`, and `evalCall_returns` its instance for a call with no
arguments, which keeps or destroys the result.

## Calls inside expressions

A call inside an expression changes the store, so scalar expression
evaluation is an `Executes` fact, not a read-only one
(`ScalarEvaluation`, `ScalarRuns`). Under `SafeCalls`, evaluating a
well-typed expression gives a value of its type and extends the store:
it keeps every cell it starts from and may only add new ones (`Extends`,
`evalScalarTyped`). The
proofs follow the interpreter's order. The operands of an operator run
left to right, each call with its effects, before the operator loads
them; the left operand, located first, still holds its value in the
store that the right one leaves (`OperandAt.extend`,
`ScalarFrame.extend`). A short-circuit operator runs its right operand
only when the left one does not decide the result, and `print` evaluates
every argument before it writes any. The theorems state what each step
gives, not the order itself; the outputs in
`MojoGrimoireTest/Soundness/CallOperands.lean` pin the order against the
compiler. A call's result
has the callee's declared result type (`evalResult_call`), and the
frame of the caller survives every call.

The typing gives a call the callee's result type (`ScalarTypedAs.call`),
which may be `None` (`ValueTy`). Where an `Int` or a `Bool` is required,
the check rejects `None`: as an operand, an initializer, an assigned
value, a condition or a printed value (`notPrintable`,
`checkedScalarPrintArg`). Of the positions that use a value, only
`return` accepts it, in a function returning `None`, as the compiler
does; a call statement discards it.

## Returns

`ExecResult` takes a postcondition `ret` for a `return` that leaves the
code; it defaults to `False`, so code proved without it never returns.
`RunsStmt`, `RunsBlock` and `RunsScope` take the body's result type
`res` and a flag `live`: the code finishes normally only if `live` holds,
and a `return` from it gives back a value of the type `res` with the
caller's cells untouched (`ReturnPost`). `runBody` catches the return
(`runBody_of_block`). A `return` moves an owned variable out or computes
its value (`evalScalarReturn`), then destroys the owned locals itself
(`RunsStmt.ret`).

On the checker side, a `return` leaves the state unreachable
(`checkedRetStmt`). Reachability is syntactic: after a statement the
state is live exactly when it was live before and the statement can fall
through (`falls`, `fallsBlock`). A branch that cannot fall through takes
no part in the join, and a loop whose body cannot fall through runs it at
most once. A write on a path that returns does not reach the code after
the statement (`scalarWrites`). In unreachable code the checker skips
its flow checks, so the facts about types and frames are proved in every
mode (`ScalarMode`), live or not, in the flow or the type phase, and the
run facts only where the flow phase is live (`Strict`).

A body that reaches its end returns `None`. The type phase records the
missing return of every function (`checkTypes_fun`), and acceptance
requires that there is none (`accepted_fun_ends`): the end of a body is
reachable only in a function returning `None`. A function with a result
whose end is reachable is rejected, even `while True: return 1`, whose
end the checker treats as reachable.

Calls with arguments, parameters by convention, argument exclusivity
and operand order remain in #33.
