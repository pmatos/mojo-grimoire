# Current decisions: closures and functions inside functions

This page continues [semantics.md](semantics.md) with a `def` inside a
function, its capture list, `lambda`, and function types that are not `thin`
(#937). The rule and its probes are in
[tests/sweep/closures](../../tests/sweep/closures/README.md) and
[closures-types](../../tests/sweep/closures-types/README.md).

## Closures are replaced before the checks

The rule says that a closure is a struct with a field for each `var` capture,
and that a call passes it each variable that it refers to. So the core language
has no closures. The pass that replaces
[compile-time code](semantics-compile-time.md) replaces them too, and the
checks, elaboration and the interpreter see only structs, functions and calls:

- A plain nested `def` is a function `f__cN` of the program.
- A closure is a struct `closure__cN`. Its fields are the `var` captures, its
  initializer copies or moves them in, and its `__call__` runs the body.
- Each variable that the closure refers to is one more parameter of `__call__`,
  which every call passes by name. Which variable it is is known from the type
  of the closure, since each `def` has a type of its own. A function that takes a
  closure has these parameters too, and is copied once for each closure type
  (`MojoGrimoire.Comptime.Hidden`).
- A statement `_ = x` after the statement that uses a closure keeps `x` alive
  where no call passes it (`keeping`).
- The origin of a result, `-> ref[x] T`, names the parameter that takes `x`. Where
  the closure does not refer to `x`, it names one more parameter that the body
  cannot reach, so that each `return` is checked by the ordinary rule
  (`MojoGrimoire.Comptime.ResultOrigins`).
- `f.x` of a variable that `f` refers to is a value of a struct with no members
  (`heldReference`).

So the rules of aliasing, lifetimes and references of the closure's variables are
those of ordinary arguments, with nothing added to the checks.

Rejected: a value that holds references, as the views of lists have it. It would
have needed the origins of a reference in the type of every struct, list and
function that a closure passes through. A closure needs less, because its type
already names the variables. Values that hold any reference wait for pointers and
origins (#1822).

## Where errors are found

Every body is checked where its `def` stands, called or not. The pass puts a
copy of the function around it, up to the `def`, before the body, so that the
errors before it come first. Uninitialized values and missing returns come after
all other errors, first in the closures (`lateOrder`). A move of a variable
through a reference is found between the two (`State.moves`).

An error of a closure is reported in the declaration `closure__cN.body`, and one
of a plain nested function in `f__cN`.

The classes of these errors are in
[conformance-classes-closures.md](conformance-classes-closures.md).

## Function types as traits

`def(Int) -> Int` is a trait whose name is its text, with the one method
`__call__`. The program gets such a trait when a type names it
(`MojoGrimoire.Comptime.FunctionTraits`).

A call through such a bound takes the names, the markers and the default values of
the bound. The copy of a generic function for one closure knows the closure's
own `__call__` only, so each call there is written for its parameters
(`ownArgs`). A plain function given for `F` gets a type with the names of
the bound instead (`asBound`).

## Left open

A body that changes a `var` capture is outside the subset. The pinned compiler
accepts it and may then read memory that it has freed. Whether the change should
last until the next call or be an error is a question for Modular: ruled on
2026-12-22.

What still differs is in the status of the probes' README and in Appendix A.
