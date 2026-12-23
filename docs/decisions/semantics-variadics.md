# Parameters that take any number of arguments

How the model gives meaning to `def f(*xs: X)`
([#1917](https://github.com/pmatos/mojo-grimoire/issues/1917)). The rule, with
its probes, is in [variadics](../../tests/sweep/variadics/README.md), and the
choice between overloads in
[variadic-overloads](../../tests/sweep/variadic-overloads/README.md).

## One copy for each number of arguments

The rule says that a call with `n` arguments for `*xs` is a call of the function
with `n` parameters in that place. So inference does what the rule says:
`Parse.withPacks` replaces a declaration `f` that has a `*xs` by copies `f*0`,
`f*1`, `f*2`, one for each number that a call in the program gives. The checker,
the calculus and most of the interpreter then see only functions with fixed
parameters, and everything they know about conventions, conversions, exclusivity
and deaths holds without a change.

The alternative was a list of references as a new kind of value, passed as one
argument. Each rule about an argument would then have needed a second form for an
element of that list.

Three things follow:

- The copy for one argument keeps the name `f`. It is always there, so the body
  is checked once even if nothing calls `f`, and it stands for the declaration
  where a call chooses among overloads or a trait asks for a method. A mistake in
  the body is reported there.
- A copy can call another function with `*xs`, so the copies are found in rounds.
  A function that calls itself with one argument more each time has no end: after
  eight rounds the last call names a copy that does not exist.
- A generic function has generic copies, whose type parameters stand for types of
  their own.

## The order of the parameters

In a copy, the parameters for `*xs` come before the others, after a receiver
(`Core.packFirst`). A call evaluates its arguments in the order of the text and
does all later steps in the order of the parameters, as a call with keywords does.
The compiler does the later steps for `*xs` first, so this order gives the right
one, and the machinery of keyword arguments does the rest.

## `xs` in the body

The body starts with `ref xs = $gather f*n(xs*0, …, xs*(n-1))`. The function
`$gather` is declared like any function that returns a reference to one of its
parameters, with all of them as origins, so to the checker `xs` is an array that
refers to all the arguments. That gives rule 3 without more work: a use of one
element is a use of all, so the elements of a `var *xs` die together. The
interpreter does not run its body. It makes a value that holds the location of
each argument, and an index into it goes to that location (`Interp.gathered`).

`Parse.PackBody` rewrites the uses that an array would not have or would have in
another way. A loop over `xs` becomes one over its indices, `print(xs)` writes the
elements as a tuple, and `xs` anywhere else is a value of a struct `VariadicList`
with no methods and no copies, so the checker finds the errors that the compiler
finds. An index goes through a function that takes an `Int`, because an array
accepts more.

## An index out of range

The compiler does not check `xs[i]`, and the program reads other memory
(modular/modular#2864, not planned). The model stops the run, as for a list.

## `*e` in a call

`g(*xs)` is written out as the elements of `xs` when a declaration of `g` with a
`*ys` can take them. Otherwise it is the class `badUnpack`. The compiler does not
know how many elements `xs` has, so it never takes a function with fixed
parameters. The model does, among overloads, when the number fits. That is a known
difference (`sp_unp_overl_mixed`).

## Overloads with parameters in brackets

The pass for compile-time code replaces a call of a generic function by a call of
one of its copies, before inference ranks overloads. So the choice has to be made
in that pass, and it must be the same choice as for all other overloads. The pass
therefore does not rank anything itself. It writes a small program in which each
candidate that can take the call stands as a plain function `rival__of`, with the
types that the call gives it, and asks inference which one a call of
`rival__of` runs (`Comptime.chooseRival`). Two facts that a plain function does not
show go beside its markers (`Core.Markers`): the number of its parameters in
brackets and which of its parameters are generic.

The alternative was a second table of costs in the pass. Conversions, literals,
`*xs`, keywords and default values would each have needed a second form there.

A call in a generic body chooses once for all types. The pass that checks every
declaration makes the choice with the type parameters unknown and keeps it, and the
copies of the body look it up by the body and the text of the call.

## Initializers with parameters in brackets

A call of a struct chooses among its initializers in the same way. The copy is harder
to name. All initializers of a struct are called `__init__`, and a call finds one by
its arguments, not by a name. Two copies of one initializer may even have equal
parameters. So each copy gets one more parameter, which can be given only by its name,
`$of3`, and the call that chose this copy passes it (`Comptime.taggedInit`). Then the
ordinary choice finds that copy and no other.

The alternative was a name of its own for each copy, as functions have. But the
checker, the calculus and the proofs know what an initializer is by its place in the
struct, and each of them would have needed a second kind.

A conversion by an `@implicit` initializer is found by inference, which runs after this
pass. The model says that it does not cover a struct that has such an initializer with
parameters in brackets.

## What is left

Packs of several types, `[*ns: Int]`, `**k`, and such a function as a value. The
[status](../../tests/sweep/variadics/README.md#status) lists the probes.
