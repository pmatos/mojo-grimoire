# Programs of scalar functions

Theorem `soundScalarFunctions` proves `ScalarFunctions` sound (#33),
[under the conditions of the main theorems](covered-programs.md).
Every such accepted source program of the fragment, after one
elaboration, finishes, runs out of fuel or reports an allowed error at
every fuel: it is never stuck. It follows from a wider fragment, which
contains the first version of the one of [list locals](list-locals.md)
(`ScalarFunctions.lists`, `ListFunctions.v1.ops`) and whose
`runOpWritten` allows every interpreter stack depth as well as
every amount of fuel. So does `soundScalarMain`
(`ScalarMain.functions`). The lemmas named here are stated for that
fragment, whose functions may also take `read` struct parameters
([structs.md](structs.md)).

## The fragment

`ScalarFunctions` admits a program of any number of functions, under any
names and in any declaration order (`scalarFun`), beside struct
declarations with no destructor, which elaboration leaves as they are and
which no call in a function body reaches ([structs](structs.md)). Each function:

- takes parameters of type `Int` or `Bool`, passed `read`, `var` or `mut`
  (`scalarParam`);
- returns `None`, `Int` or `Bool`, and has no origin;
- has a body in the scalar grammar of [the scalar fragment](scalar-main.md)
  (`scalarStmt`, `scalarExpr`).

Acceptance requires one function to be `main`, which then takes no
parameters (`accepted_main_params`). A body may call any function, itself
included, so mutual and unbounded recursion are in the fragment. A call
passes scalar arguments: literals, variables, operations and other calls,
such as `f(g(x), y + 1)`. The argument of a `mut` parameter is a
variable. A call may be a statement that discards its result
(`Stmt.expr (.call f args)`), or an expression in any position:

- an operand of an arithmetic, comparison, negation or short-circuit
  operator;
- an initializer, an assigned value, a condition, a printed value or a
  returned value;
- an argument of another call.

A body may `return` with a scalar value (`.ret (some e)`) or without one
(`.ret none`), anywhere, in a branch or a loop too. A call may name any
function of the program. `len` called with one argument runs a function
named `len` when the program declares one, and the standard library's
`len` otherwise (see below).

## Safe calls

The statement results quantify over every fuel, so a callee's safety
has to come from smaller fuel. `RunsStmt`, `RunsBlock` and `RunsScope`
assume `SafeCalls prog fuel`. It says that every function of the
program, at any fuel below the statement's, is safe to run from any
variables that bind its parameters (`ParamCells`). Those variables bind
the parameters in order, each to a cell holding a value of the
parameter's type, owned when the parameter is `var`. A safe body:

- gives back a value of its result type (`Returns`);
- changes no cell but those of its parameters and the ones it allocates
  (`Confined`);
- leaves a whole value of its type, a scalar or a struct, in the cell of
  each parameter it does not own, `read` or `mut` (`Borrowed`);
- or runs out of fuel or stack, or stops at an index out of bounds.

`opBodyRuns` proves a body safe at a fuel from `SafeCalls` at that
fuel, and `opSafeCalls` closes the loop by induction on fuel. A run
that never returns ends in `outOfFuel`, which the statement allows. The
general call lemma `callFun_of_body` covers any function, arguments,
cleanup and start environment. `runMain_of_body` is its instance for
`main`, and `callFun_mut` its instance for a call of a function of the
fragment.

## The frame of a call

A call preserves the caller's state except where its `mut` arguments
allow. `callFun_mut` states it from the store the caller had before its
arguments: that store keeps every cell, but the cell of a variable passed
`mut` may come to hold another scalar of the same type. The temporaries
that the arguments make lie past it, and the call destroys them. This is the relation
`Overwrites env old new`, with `env` the variables passed `mut`
(`mutBindings`).

The proof rests on every statement being `Confined`: it changes no cell
of the store it starts from that its starting variables do not name, and
the variables it adds live in new cells. `ScopePost` carries this fact.

- A body starts with its parameters. Binding puts a `read` or `var`
  parameter in a new cell past every cell of the caller, and a `mut`
  parameter in the cell of the caller's variable passed to it
  (`bindParams_scalar`).
- Exit cleanup destroys the owned locals and `var` parameters, and skips
  the `read` and `mut` ones, whose cells keep a whole value of their type
  (`destroyOwnedScalar` at the end of the body, `destroyOwnedBindings` on
  a `return`).
- So the body changes, of the caller's cells, only those of the variables
  passed `mut`, each from a scalar of the parameter's type to another
  (`ConfinedTo.overwrites_bound`).

An argument passed to a `var` parameter is owned by the callee, but an
`Int` or a `Bool` is passed by value (`passedByValue_scalar`): the callee
owns a copy in a cell of its own, and the caller's cell is not changed.
Within this fragment, the frame's exception for owned arguments is
therefore empty.

The arguments may contain calls of their own, so `evalCall_returns`, and
every expression and statement, state the union: `Overwrites env` for the
caller's variables. The caller's `ScalarFrame` survives it
(`ScalarFrameAt.overwrite`, `RunsStmt.call`), and so does every operand
located before the call (`OperandAt.overwrite`, `PendingAt.overwrite`).

The frame relates validation's variables to the run's environment by
name, not by position (`ScalarFrame`). Validation lists a function's
parameters in the reverse of the order in which the run binds them. Each
variable that is no reference has a cell, found by its name, holding a
blank or a value of its type as validation's state of it says
(`ScalarCell`); two of them share a cell only when both are `read`, and a
reference bound with `ref` has no cell of its own
([references](references.md#step-2-the-shared-frame-restated)). The
variables of an inner scope give way, at its exit, to the outer ones,
which keep the names they had (`ScopePost.outer`, `ScalarFrameAt.exit`).
The cell of a variable the function does not own, a `read` or a `mut`
parameter, always holds a whole value of its type, a scalar
(`ScalarCell.borrowed`) or a struct (`BorrowCell`), and a `return`
passes that on to its caller (`ReturnPost`).

## Parameters by convention

- **`read` and `var`.** The argument is read into a value, and the callee
  gets a copy in a cell of its own, owned for `var`. A `var` parameter the
  callee assigns is not the caller's variable. A `read` parameter cannot
  be assigned: validation rejects the assignment, and a `return` of it
  reads it rather than moving it out. The "borrow the callee cannot
  write" case of `read` arises only for values passed by reference,
  structs (#34) and lists (#36).
- **`mut`.** The argument is located, not read (`prepareArg` gives
  `.arg (.place r)`), and binding gives the callee the caller's cell, not
  owned. The callee's assignments to it write the caller's variable
  (`RunsStmt.assign`), its exit cleanup skips it, and a `return` of it
  reads it.

On the checker side, a call with scalar arguments changes nothing in the
checker's state but the changes it records, in the flow and type phases,
wherever it appears and however its value is used
(`checkedCallOperand`). `CheckReads` states this of every check of an
expression. Each argument is checked as an operand of its parameter's
type (`scalarArgument`, `scalarArguments`). The argument of a `mut`
parameter must be a variable (`notPlaceMut`): a `read` parameter or a
literal passed `mut` is rejected. The call records a change of each
variable passed `mut` (`scalarChangedArgs`, `changePlaceReads`). No
reference is bound with `ref`, so the change invalidates nothing. A place
read late is checked again, which only reads the state
(`recheckLocsReads`). Success gives the callee
(`ScalarCallee`) and types the call at its result type, each argument at
its parameter's type (`ScalarTypedAs.call`). A local of type `Int` or
`Bool` cannot be called, so a local named like the function hides it and
the call is rejected (`rejectCalledVar_unbound`).

## Argument exclusivity

Exclusivity is proved from the checker, not assumed. The locations a
call passes are exactly the variables its `mut` arguments reach, a
reference reaching the variable it points into (`scalarLocationArgs`,
`varRoot`), and the exclusivity check succeeds only when they are pairwise
distinct (`exclusiveMut`). `ScalarTypedAs.call` records this
(`exclusive`), and the run uses it to give the `mut` parameters cells
apart (`argLocs_nodup`). A variable passed both `mut` and `read` is no
clash: the `read` argument is a copy, as the compiler accepts (#217).

## Order of evaluation

Module `ScalarOrder` states the order in which operands and arguments are
evaluated and read. The statements are over the whole machine a run
leaves, its store and its printed lines (`RunsAs`, module `Runs`), so
the order shows in the output of the calls in the operands as well as in
their writes. Each rule takes any description of the runs of the parts
and gives one of the whole, and the soundness proofs are instances of
it:

- `binaryOrder`: an arithmetic operator or a comparison evaluates its
  left operand, then its right one from the machine the left one leaves,
  then reads both from the machine the right one leaves. A variable
  operand is located, not read (`operandVar`); any other operand is
  evaluated at once (`operandNow`). So in `a + get(a)` the left `a` is
  read after `get` wrote it. `arithmeticStep` is derived from it.
- `logicOrder`: `and` and `or` read the left operand as soon as it is
  evaluated, before the right one runs, which runs only when the left one
  does not decide. The `and`/`or` case of `evalScalarTyped` is derived
  from it.
- `argsOrder`, `argsDone`: a call's arguments are evaluated left to
  right, each from the machine the one before it leaves.
  `evalArgs_typed` is derived from them.
- `callOrder`: a call evaluates its arguments, reads them from the
  machine the last one leaves, and runs the function from there. A
  variable passed by value is located, not read, when it is evaluated
  (`prepareVar`). `evalCall_returns` is derived from it.
- `partsOrder`, `partsDone`, `printOrder`: `print` evaluates its
  arguments left to right, each from the machine the one before it
  leaves (`printPart`), reads every one from the machine the last one
  leaves, and writes its line there, after every line its arguments
  wrote. `execScalarPrint` is derived from them (`partsScalar`).

So, but for the left operand of `and` and `or`, which decides whether
the right one runs, copied operands are read only after every operand is
evaluated. The
reads change nothing (`loadArgs_loads`, `Loads.read`), so the order of
the reads among themselves does not show in this fragment: the
interpreter reads the copies into `var` parameters first, and no theorem
states that, because no program of the fragment can tell.

`MojoGrimoireTest/Soundness/OperandOrder.lean` derives by proof that:

- `x + e` reads `x` from the machine `e` leaves;
- `x and e` reads `x` before `e` runs;
- `f(x, e)` passes the value `x` holds once `e` has run;
- in `a + b`, the lines `a` prints come before those `b` prints;
- `print(x, e)` writes the value `x` holds once `e` has run, after the
  lines `e` prints.

The outputs in `Arguments.lean`, `CallOperands.lean` and
`MutArguments.lean` pin the same orders against the compiler, among them
`a + get(a)`, `two(a, get(a))` and `print(b, get(b), b)`.

## Literal text in print statements

A print statement of the shared grammar (`OpFunctions`) may interleave
scalar expressions and string literals (#36, step 8, G1). A string
literal has to be a whole argument. It supplies text directly and needs
no scalar type. This changes neither the pinned fragments nor the
arguments of a call of `print` used as a value.

`tempPrintArgs` and `printOps_field` keep the literals unchanged through
elaboration. `checkedScalarPrint` gives a scalar derivation or a literal
for each argument. The cases in `Check/PrintCases.lean` show why the
literal has no delayed read or getter cleanup. In `partsScalar`, a
literal leaves the store unchanged. A variable printed before a literal
is still read after every argument has run.

`MojoGrimoireTest/Soundness/PrintStrings.lean` checks the outputs recorded
from the pinned Mojo. In `print(x, "then", change(x), "last", xs[0])`,
`change` sets `x` to 7, prints `changed` and returns 3. The next line is
`7 then 3 last 4`. A separate case checks that a string literal before
an uninitialized variable leaves the read rejected.

## Calls inside expressions

A call inside an expression changes the store, so scalar expression
evaluation is an `Executes` fact, not a read-only one
(`ScalarEvaluation`, `ScalarRuns`). Under `SafeCalls`, evaluating a
well-typed expression gives a value of its type and overwrites the store
for the caller's variables (`Overwrites`, `evalScalarTyped`). A call's
result has the callee's declared result type (`evalResult_call`).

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
`RunsStmt`, `RunsBlock` and `RunsScope` take the body's result type `res`
and a flag `live`. The code finishes normally only if `live` holds, and a
`return` from it gives back a value of the type `res` with the caller's
cells untouched (`ReturnPost`). `runBody` catches the return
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
requires that there is none (`accepted_fun_ends`). The end of a body is
therefore reachable only in a function returning `None`. A function with
a result whose end is reachable is rejected, even `while True: return 1`,
whose end the checker treats as reachable.

## Calls named `len` and `S.__bool__`

- **`len` with one argument.** When the program declares a function named
  `len`, the call is an ordinary call: the signature lookup finds it, and
  the checker's builtin arm is never reached. When it declares no function
  and no struct of that name, the call runs the standard library's `len`. Its argument must be an `Int`,
  a SIMD vector of width one, and the call gives `1`. A `Bool` or `None`
  argument is rejected with `noMatchingInit`, as the compiler rejects it
  ("no matching function in call to 'len'"). `ScalarTypedAs.len` types
  it; `lenCallReads` and the `len` arm of `checkedCallOperand` prove the
  check; `evalCall_len` and `ScalarEvaluation.len` (module `ScalarLen`)
  prove the run, as a value, an operand, a result and a statement. A
  local named `len` hides both, and the call is rejected
  (`missingMethod`). Any other undeclared name, `range()` included, is
  rejected.
- **`S.__bool__(e)`.** No source text declares a function under that
  name, but a hand-built program can. When the program declares no
  struct `S`, the checker's struct-test arms around `and`, `or` and `not`
  check nothing (`testOperand_none`, `boolTest_free`), and the
  interpreter copies no operand into a `var self` (`copiedTest_free`), so
  the call is an ordinary call. `not`
  of such a call that gives an `Int` is rejected, a rejection that
  soundness does not need.

## Acceptance and elaboration

Acceptance runs the flow check of every declared function, whatever the
recorded declaration order, and declares the `main` that a run looks up
(`accepted_fun_block`, `accepted_main`). Each body is checked from the
frame of its parameters (`funStart`), in the ordinary pass that
acceptance always runs. Acceptance also gives the parameters distinct
names (`accepted_params_distinct`).

Elaborating a scalar function with a scalar source body whose calls run
no code of a struct changes nothing
(`elabFun_struct`, `elabProgram_struct_source`), and inserts no
temporary and no drop:

- an `Int` or `Bool` parameter owns no slot that a drop destroys
  (`ownedParams_struct`), and its source declarations own none either;
- a call's scalar arguments elaborate to themselves (`elabOps_field`),
  a variable passed `mut` included;
- a returned value is a variable moved out or read, or an operation that
  keeps no owned slot alive (`elabReturn_field`);
- a call gives back `None`, an `Int` or a `Bool`, which needs no
  destruction, and no reference, so it gets no temporary
  (`buildInPlace_field`, `elabExpr_field`).

## Tests

Each covered program in these files parses into the fragment, is source
syntax, is accepted and elaborates to itself, and its output matches the
reference compiler:

- `MojoGrimoireTest/Soundness/Calls.lean`: call statements, self and
  mutual recursion;
- `Returns.lean`: early returns in branches and loops, results;
- `CallOperands.lean`: calls inside expressions;
- `Arguments.lean`: `read` and `var` parameters, nested calls;
- `MutArguments.lean`: `mut` parameters, exclusivity;
- `CallNames.lean`: `len` and `S.__bool__`; the hand-built `S.__bool__`
  program has the model's outcome alone.

The rejections they pin are the compiler's too.

## Outside the fragment

The fragment is scalar: every parameter, variable and result is an
`Int`, a `Bool` or `None`, and no call runs code of a struct. Epic #30
assigns the rest to its later
issues: structs, copies and moves to #34, destruction to #35, lists to
#36, and references, with the fragment restriction removed, to #37. The
first step of #36 widens it to [list locals](list-locals.md).
