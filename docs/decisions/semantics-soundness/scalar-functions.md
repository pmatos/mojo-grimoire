# Programs of scalar functions

Theorem `soundScalarFunctions` proves `SoundOnSource ScalarFunctions`,
the first five steps of #33. The
fragment has no structs and any number of functions, under any names and
in any declaration order. Each takes parameters of type `Int` or `Bool`,
passed `read`, `var` or `mut` (`scalarParam`), returns `None`, `Int` or `Bool`,
has no origin, and has a body in the scalar grammar of
[the scalar fragment](scalar-main.md). Acceptance requires one of them to
be `main`, which then takes no parameters (`accepted_main_params`). A body
may call any of them, itself included, so mutual and unbounded recursion
are in the fragment. A call passes scalar arguments: literals, variables,
operations and other calls, such as `f(g(x), y + 1)`; the argument of a
`mut` parameter is a variable. It may be a
statement that discards the result (`Stmt.expr (.call f args)`) or an
expression: an operand of an arithmetic, comparison, negation or
short-circuit operator, an initializer, an assigned value, a condition, a
printed value, a returned value or an argument. A call may name any
function of the program, whatever its name: `len` called with one
argument runs a function named `len` when the program declares one, and
the standard library's `len` otherwise. A body may `return` with a scalar value
(`.ret (some e)`) or without one (`.ret none`), anywhere, in a branch or
a loop too. `runScalarFunctions` allows every interpreter stack depth as
well as every amount of fuel, and `soundScalarMain` follows from it
(`ScalarMain.functions`).

Acceptance runs the flow check of every declared function, whatever the
recorded declaration order, and declares the `main` that a run looks up
(`accepted_fun_block`, `accepted_main`). Each body is checked from the
frame of its parameters (`funStart`), in the ordinary pass that
acceptance always runs; acceptance also gives the parameters distinct
names (`accepted_params_distinct`). Elaborating a scalar function with a
scalar source body changes nothing, whatever its name and result, call
statements, arguments and returns included: an `Int` or `Bool` parameter
owns no slot that a drop destroys (`ownedParams_scalar`), its source
declarations own none either, a call's scalar arguments elaborate to
themselves (`elabOps_scalar`), a returned value is a variable moved out or
read, or an operation that keeps no owned slot alive, and a call gives
back `None`, an `Int` or a `Bool`, which needs no destruction, and no
reference, so it gets no temporary (`throughRef_scalar`,
`elabExpr_scalar`, `elabReturn_scalar`, `elabFun_scalar`,
`elabProgram_scalar_source`). Elaboration inserts no temporary and no
drop. The tests in `MojoGrimoireTest/Soundness/Calls.lean`,
`MojoGrimoireTest/Soundness/Returns.lean`,
`MojoGrimoireTest/Soundness/CallOperands.lean`,
`MojoGrimoireTest/Soundness/Arguments.lean` and
`MojoGrimoireTest/Soundness/MutArguments.lean` check this on parsed
programs with branches, loops, early returns, self and mutual recursion,
calls inside expressions, calls with arguments and `mut` parameters. Their
outputs match the reference compiler. A `mut` parameter owns no slot, and
a variable passed to it elaborates to itself.

## Calls named `len` and `S.__bool__`

Step 5 of #33 admitted the two calls that the grammar had left out.

- **`len` with one argument.** When the program declares a function named
  `len`, the call is an ordinary call: the signature lookup finds it, and
  the checker's builtin arm is never reached. When it declares none, the
  call runs the standard library's `len`. Its argument must be an `Int`, a
  SIMD vector of width one, and the call gives `1`: a `Bool` or `None`
  argument is rejected with `noMatchingInit`, as the compiler rejects it
  ("no matching function in call to 'len'"). `ScalarTypedAs.len` types it;
  `lenCallReads` and the `len` arm of `checkedCallOperand` prove the
  check; `evalCall_len` and `ScalarEvaluation.len` (module `ScalarLen`)
  prove the run, as a value, an operand, a result and a statement. A local
  named `len` hides both, and the call is rejected (`missingMethod`).
- **`S.__bool__(e)`.** No source text declares a function under that name,
  but a hand-built program can. With no structs, the checker's struct-test
  arms around `and`, `or` and `not` check nothing (`testOperand_nil`), and
  the interpreter copies no operand into a `var self` (`copiedTest_nil`), so
  the call is an ordinary call. `not` of such a call that gives an `Int` is
  rejected, a rejection that soundness does not need.

Elaboration inserts nothing for either. The tests are in
`MojoGrimoireTest/Soundness/CallNames.lean`; the outcomes of the parsed
programs are the reference compiler's, and the hand-built `S.__bool__`
program has the model's outcome alone.

## Calls

The statement results quantify over every fuel, so a callee's safety has
to come from smaller fuel. `RunsStmt`, `RunsBlock` and `RunsScope` assume
`SafeCalls prog fuel`: every function of the program, at any fuel below
the statement's, run from any variables that bind its parameters, in
order, each to a cell of its own holding a value of the parameter's type,
owned when the parameter is `var` (`ParamCells`), gives back a value of
its result type (`Returns`), changes no cell but those of its parameters
and the ones it allocates (`Confined`), and leaves a scalar of its type
in the cell of each parameter it does not own, `read` or `mut`
(`Borrowed`), or runs out of fuel or stack. `scalarBodyRuns` proves a body safe at a fuel from `SafeCalls`
at that fuel, and `scalarSafeCalls` closes the loop by induction on fuel.
A run that never returns ends in `outOfFuel`, which the statement allows.

A call changes the caller's cells only where it may because every
statement is `Confined`: it changes no cell of the store it starts from
that its starting variables do not name, and the variables it adds live
in new cells. `ScopePost` carries this fact. A body starts with its
parameters. Binding puts a `read` or `var` parameter in a new cell past
every cell of the caller, and a `mut` parameter in the cell of the
caller's variable passed to it (`bindParams_scalar`). The body and its
exit cleanup (`destroyOwnedScalar` at the end of the body,
`destroyOwnedBindings` on a `return`; both destroy the owned locals and
`var` parameters and skip the `read` and `mut` ones, whose cells keep a
scalar) therefore change, of the caller's cells, only those of the
variables passed `mut` (`mutBindings`), each from a scalar of the
parameter's type to another (`Confined.overwrites_bound`,
`callFun_mut`). That is the relation `Overwrites env old new`: the
store keeps every cell, but a cell of a variable of `env` that holds a
scalar may come to hold another of the same type. `callFun_mut` states it
for the call itself, from the store its arguments leave, with `env` the
variables passed `mut` (`mutBindings`): every other cell keeps its
contents. The arguments may contain calls of their own, so
`evalCall_returns`, and every expression and statement, state the union,
`Overwrites env` for the caller's variables. The caller's `ScalarFrame` survives it
(`ScalarFrame.overwrite`, `RunsStmt.call`), and so does every operand
located before the call (`OperandAt.overwrite`, `PendingAt.overwrite`).

A `read` or `var` parameter of type `Int` or `Bool` is passed by value
(`passedByValue_scalar`): the callee gets a copy in a cell of its own, so
a `var` parameter it changes is not the caller's. A `mut` parameter is
passed by reference: the argument is located, not read (`prepareArg`
gives `.arg (.place r)`), and binding gives the callee the caller's cell,
not owned, so the callee's assignments to it (`RunsStmt.assign`) write
the caller's variable, and its exit cleanup skips it. A `return` of a
`mut` parameter reads it. A `read` parameter
cannot be assigned: validation rejects the assignment, and a `return` of
it reads it rather than moving it out. The "borrow the callee cannot
write" case of `read` arises only for values passed by reference, structs
(#34) and lists (#36).

The frame relates validation's variables to the run's environment by
name, not by position (`ScalarFrame`): validation lists a function's
parameters in the reverse of the order in which the run binds them. Each
variable has a cell of its own, found by its name, holding a blank or a
value of its type as validation's state of it says (`ScalarCell`), and
the variables of an inner scope give way, at its exit, to the outer ones,
which keep the names they had (`ScopePost.outer`, `ScalarFrame.exit`).
The cell of a variable the function does not own, a `read` or a `mut`
parameter, always holds a scalar (`ScalarCell.borrowed`), and a `return`
passes that on to its caller (`ReturnPost`).

On the checker side, a call with scalar arguments changes nothing in the
checker's state but the changes it records, in the flow and type phases,
wherever it appears and however its value is used (`checkedCallOperand`).
`CheckReads` states this of every check of an expression: from the frame,
whatever changes are recorded so far, a successful check changes nothing
but the list of recorded changes, about which it says nothing. Each
argument is checked as an operand of its parameter's type (`scalarArgument`, `scalarArguments`); the
argument of a `mut` parameter must be a variable (`notPlaceMut`), and the
tests pin that a `read` parameter or a literal passed `mut` is rejected.
The locations passed are exactly the variables passed `mut` (`scalarLocationArgs`), and the exclusivity
check succeeds only when they are pairwise distinct (`exclusiveMut`):
an accepted call passes distinct variables to its `mut` parameters,
which `ScalarTypedAs.call` records (`exclusive`) and the run uses to give
the parameters cells apart (`argLocs_nodup`). The call records a change of
each of them (`scalarChangedArgs`, `changePlaceReads`); no reference is
bound with `ref`, so the change invalidates nothing, and a variable read
late is checked again, whatever changes were recorded since
(`unchangedVar`, `scalarRecheckLocs`). `instCall` records nothing outside the
instantiation phase, and a callee with no origin returns no reference, so
the operand-order checks find no place in it (`lateLocs_call`). Success
gives the callee (`ScalarCallee`) and types the call at its result type,
each argument at its parameter's type (`ScalarTypedAs.call`). A local of
type `Int` or `Bool` cannot be called, so a local named like the function
hides it and the call is rejected (`rejectCalledVar_unbound`). Of the
interpreter's builtin arms, only `len` is reached, by a call of `len`
with one argument when the program declares no function of that name,
and it is proved (see above); any other undeclared name, `range()`
included, is rejected. A call statement checks the call as an
expression (`checkedScalarCall`).

The interpreter evaluates every argument of a call before it reads any.
`evalArgs_scalar` gives each evaluated argument its parameter's type: a
copy or a load of an operand of that type, or a value of it. The call
reads each, from the store the last argument leaves, into a value of that
type (`pendingValues_args`, `callOrder`). The general call lemma `callFun_of_body` covers any
function, arguments, cleanup and start environment. `runMain_of_body` is
its instance for `main`, and `evalCall_returns` its instance for a call
of a function with scalar parameters, which keeps or destroys the result.

## Order of evaluation

Step 5 of #33 states the order in which operands and arguments are
evaluated and read (module `ScalarOrder`). The statements are over the
whole machine a run leaves, its store and its printed lines (`RunsAs`,
module `Runs`), so the order shows in the output of the calls in the
operands as well as in their writes. Each rule takes any description of
the runs of the parts and gives one of the whole, so the soundness proofs
are instances of it:

- `binaryOrder`: an arithmetic operator or a comparison evaluates its left
  operand, then its right one from the machine the left one leaves, then
  reads both from the machine the right one leaves. A variable operand is
  located, not read (`operandVar`); any other operand is evaluated at once
  (`operandNow`). So in `a + get(a)` the left `a` is read after `get`
  wrote it. `arithmeticStep` is derived from it.
- `logicOrder`: `and` and `or` read the left operand as soon as it is
  evaluated, before the right one runs, which runs only when the left one
  does not decide. The `and`/`or` case of `evalScalarTyped` is derived
  from it.
- `argsOrder`, `argsDone`: a call's arguments are evaluated left to
  right, each from the machine the one before it leaves. `evalArgs_scalar`
  is derived from them.
- `callOrder`: a call evaluates its arguments, reads them from the
  machine the last one leaves, and runs the function from there. A
  variable passed by value is located, not read, when it is
  evaluated (`prepareVar`). `evalCall_returns` is derived from it.

The reads change nothing (`loadArgs_loads`, `Loads.read`), so the order of
the reads among themselves does not show in this fragment: the
interpreter reads the copies into `var` parameters first, and no theorem
states that, because no program of the fragment can tell. The examples in
`MojoGrimoireTest/Soundness/OperandOrder.lean` derive by proof that `x + e`
reads `x` from the machine `e` leaves, that `x and e` reads `x` before `e`
runs, that `f(x, e)` passes the value `x` holds once `e` has run, and
that in `a + b` the lines `a` prints come before those `b` prints. The outputs in `Arguments.lean`,
`CallOperands.lean` and `MutArguments.lean` pin the same orders against
the compiler.

## Calls inside expressions

A call inside an expression changes the store, so scalar expression
evaluation is an `Executes` fact, not a read-only one
(`ScalarEvaluation`, `ScalarRuns`). Under `SafeCalls`, evaluating a
well-typed expression gives a value of its type and overwrites the
store: it keeps every cell it starts from but those of variables passed
`mut` to a call, which hold scalars of the same types, and may add new
ones (`Overwrites`, `evalScalarTyped`). The
proofs follow the interpreter's order. The operands of an operator run
left to right, each call with its effects, before the operator loads
them; the left operand, located first, still holds a value of its type in the
store that the right one leaves (`OperandAt.overwrite`,
`ScalarFrame.overwrite`). A short-circuit operator runs its right operand
only when the left one does not decide the result, and `print` evaluates
every argument before it writes any. `binaryOrder`, `logicOrder` and
`callOrder` state the order of operators and calls (see above). The
order of `print`'s arguments is followed by the proofs but stated by no
theorem. The outputs in `MojoGrimoireTest/Soundness/CallOperands.lean`
pin both against the compiler. A call's result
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

The close-out of the soundness page is the last step of issue 33.
