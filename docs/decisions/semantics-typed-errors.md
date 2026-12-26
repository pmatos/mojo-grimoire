# Current decisions: typed errors

This page continues [semantics.md](semantics.md) with functions that say which
type of error they raise, `raises MyError`, and handlers for one type (#1918).
The rule and its probes are in
[tests/sweep/typed-errors](../../tests/sweep/typed-errors/README.md).

## Handlers become tests of a type

`Core` keeps its one form of `try`, a body and one handler. Inference gives each
type of error to its handler and writes the handlers as one: an `if` over
`$catch`, a test of the type of the current error, whose branches start by
taking the error into the handler's variable (`$caught`) and converting it. So
the check, the destruction of values and the run learn a test and a value, and
their rules for branches do the rest. A `match` on the type in `Core` would have
needed a rule for each of them.

The errors that have no place, a type that no handler takes, two types with
nothing in common and an error that does not convert, are calls that no program
can write, put where the compiler reports them. The check gives them their class.
That way inference still rejects nothing, and the order of a program's errors is
the order of its statements.

## Conversions are made by inference

A `raise` in a `try` makes its error in the type of the handler that takes it. An
error that leaves a function is converted by a hidden function that inference
adds to the program for each pair of types it needs. The run calls it when the
variables of the function have died. The alternative, a handler around the whole
body, would keep them alive and change the order of what they print.

## One edge for each type

The state at a handler is the state that the errors of *its* types leave. So a
clause keeps its edges by type (`Clause.raised`), and a `$catch` in a condition
selects among them (`State.taking`).

## Handlers that no error reaches

The compiler rejects most programs that do anything with a value in a handler
that no error of the body can reach, although the manual promises a warning. The
model does the same: such a handler starts from a state in which nothing has a
value (`phantomOf`), and it does so again wherever two ways meet and after each
call that may raise. Three places where ways meet are left out, since only a
program that has such a handler shows them: after an `and` or `or`, after a loop
that only a `break` leaves, and a variable that a conditional expression gives
its value, which the compiler lets the program use. This follows a compiler bug that is reported and open
(modular/modular#7812). The code for it is a flag of the state, `phantom`, so that
it can go when the pin moves past the fix.

## Errors that the text has and the program that runs has not

The type of `e` follows from the text of the body, before a `comptime if` is decided
and before a type argument is known. The model infers types in the program that is left after
both. So a statement that no program can write (`mayRaiseCall`) carries the types of
these errors into inference: from the branches of a `comptime if` and the calls by a
bound (`Comptime/ErrorMarks`), and in a program without compile-time code from the
inferred generic declaration into its instances (`Parse/BoundErrors`). The `try` takes
them into account and drops the statement, so nothing after inference knows of it.
Keeping the branch that is not chosen in the program would need no such statement, but its
calls would then have to be instantiated, which the compiler does not do.

## `with` and `finally`

A `with` whose manager has an `__exit__` for errors is a `try` whose handler
calls it. The body has an error type of its own, the one that `__exit__` takes,
and the error that leaves the `with` is raised again in the type of the `try`
around it. A generic `__exit__` gets the type of the error from the errors of
the body, so the pass that expands compile-time code reads the call of it as if
it stood in a handler for all of them, and keeps it beside the manager
(`toldExit`). The compiler also counts such a body as raising wherever it is left by
`return`, `break` or `continue`, with an error that is only raised again, so the
check adds that edge (`checkEnds`).

While types are checked, every way out of a `finally` or a `with` goes on after
the cleanup, not only to where it leads (`goWay`). That is why the compiler asks
for a `return` after `try: return 1` with a `finally`.

## A name alone after `except`

`except Name:` names a type only when a struct has that name. An alias such as
`Int` or `Float64` is the variable that holds the error, and the handler takes
every error. So inference needs the list of the library's structs
(`preludeStructs`, `importedStructs`), read off the compiler name by name. A type in parentheses is
still a type, but the variable takes none, and a type that is no plain name needs
`as` (`handlerHead`).

## The error type of a function type

`def(Int) raises E -> Int` keeps `E` as a last entry of its parameters, under a
name that no program can write (`raisesName`), and a list of the parameters
leaves it out (`FnParams.toList`). A field of the function type in `Core` would
have changed every place that builds or takes apart one, the proofs included,
although all but a few of them do not care about the errors. What walks through
the types inside a type, to put a type in the place of a parameter or to find the
names in it, needs no change either. `Raising.fnTy` and `Raising.ofFnTy` are the
only two ways in and out. `raises` alone and `raises Error` are one type and have
no such entry.

## The library's `Error`

A program may declare a struct named `Error`, and `raises` alone still means the
library's type. So the run and the check record that one as `Error$builtin`, while
a program's own type `Error` keeps its name.

## The library's own types of errors

They are structs written in the language (`Parse/ErrorSource`), like the library's
other types, so nothing in the checker or the run knows them. `DictKeyError[K]` and
`EmptyOptionalError[T]` are declared with each type of dictionaries and optional
values. `EmptyDictError`, `IOError` and `IOErrorKind` have no parameters, so a program
may declare the same name: one that does not import them gets the library's type under a
name that it cannot write.

The operations on files raise the text of the system's error, and `IOError` is made
around them: a wrapper catches the text and finds the kind by the number in it. So the
run needs to know one kind of error, and the few operations whose error stays an
`Error`, such as those of a temporary file, call it without the wrapper.

`StopIteration` is declared only for a program that names it or calls `next`. In
others the error of an exhausted iterator is never seen.

## What is left

The [status](../../tests/sweep/typed-errors/README.md#status) of the
feature lists the probes.
