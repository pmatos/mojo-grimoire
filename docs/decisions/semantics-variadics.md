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
parameters. The model knows the number, so where the name has other declarations the call
names a copy of the declarations with a `*ys` only, `Parse.unpackCallee`.

## Packs, `[*Ts: Trait](*a: *Ts)`

Each argument has its own type, so there is no array that `a` could be. But the
pass for compile-time code already gives each set of values in brackets a copy of
the function, and the types are such values. So the copy has a parameter for each
argument, `a*of0`, `a*of1`, and `a[i]`, whose index the pass knows, becomes one of
them (`Comptime/Packs`). Nothing of `a` or `Ts` reaches inference, and nothing
after this pass knows about packs, but for the order of the parameters, which is
that of `*xs`.

Two things need more than that:

- A declaration is checked once for any number of arguments, where no index has a
  value. There the text of the index stands for it: each text that the body uses
  gets a parameter and a type of its own, known only by its bound. So `a[i]` used
  twice is one place, and `a[0]` beside `a[1]` is no overlap. The number of
  arguments is an unknown value, as a parameter `n: Int` is.
- The arguments for a `var *a` die together. The pass writes `_ = a` after each
  statement that uses an element, which the copy has as a use of each of its
  parameters. The checker then finds the last one.

The compiler destroys them earlier, before the last call that uses an element
runs. The model does not follow this: the call would read a destroyed value, so it
is reported as a likely bug of the compiler
(`docs/conformance/compiler-bugs/issue-1917-owned-pack-element.json`).

The alternative was a tuple of references as one argument. The calculus has no such
value, and the checker would have needed a rule for each use of one.

`[*ns: Int]` was already a list of values known at compile time. New is its text, and
that `*ns` and `*Ts` can stand in brackets.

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
pass. For one with parameters in brackets, inference leaves a marked call
(`Parse.openConversion?`), and the pass then runs once more and declares the
initializers that such calls ask for (`Comptime.settleConversions`).

## Arguments by other names, `var **k: X`

Such a function becomes one with a last parameter `var k: StringDict[X]`. This is what
the call `f(**d^)` runs (`Parse.takingDictionary`). A call that gives arguments for `**k`
runs a copy of the function made for their names, `f**a,b`, with one parameter for each
of them, after the others. The body of the copy begins by building `k` and moving these
parameters into it (`Parse.withKeys`). So conversions, copies, moves and deaths are those
of ordinary parameters and of an ordinary dictionary. The names of the copies come
from all the calls of the program (`Parse.programCalls`).

The alternative was to build the dictionary in the caller. But then the arguments
would be stored before a call that the choice among overloads has not made yet, and
the errors would name a call of a dictionary's method.

`StringDict[X]` is the dictionary type of the library's Mojo text with another hash
(`Core.Hasher.ofKeyword`), which is known exactly, so that the entries die in the right
order.

## Such a function as a value

A value of the type `def(*Int) thin -> Int` can be called with any number of arguments, while
the program has one copy of the function for each number. So the type stands for a
struct (`Parse.withCalledValues`). Its one field is the number of the function that the value is, and its
`__call__` has the parameters of the type and calls that function with `*xs`. Then the
copies, conversions, names and default values are those of an ordinary method. A type that converts to
another one gives the struct of the other an `@implicit` initializer. So does one whose
conversion is chosen and then fails (`Parse.conversion?`). Its parameter has a name that no program
writes, which tells which error the conversion is (`Parse.unconverted?`). Otherwise the
type would not be a candidate, and the error would be that of a call which fits nothing.

A type that names another type with `*xs` is not the same as its own text elsewhere. So it stands for a struct too, also
when it takes no `*xs` itself, and no conversion to its own text is `always` (`Parse.holdsMany`). Two functions
without a written type can share such a type in one variable, which the model gets wrong only for a function that
takes `*xs` itself (`variadics/fc_ni_assign_pack`).

A function in a variable fits no bound `F: def(…) -> …`. The type of the variable is that
of a function given by its name, so inference looks at the declaration of the variable (`Comptime.heldFunction`).
A variable whose first value is a call, and an element of a list, are not looked at.

The alternative was a function value in the calculus that stands for all the copies.
Each check and each step of a run that knows function values would then have had to choose a copy.

A `var` parameter of a call through a value, and one that stands for `*xs`, moves a
variable given at its last use. Elaboration already marks that use (`Core.movedOf`), so
the change is where a run reads the arguments (`Interp.prepareCallArg`).

A copy has the parameters for `*xs` first, since they are converted first, but its
parameters die in the order of the text. So elaboration looks up the declaration for the order
in which they die (`Elab.writtenParams`).

## What is left

An overloaded function as a value, a pack in a function type, a call of the variable of a loop over
functions, and a pack passed on as one value. The
[status](../../tests/sweep/variadics/README.md#status) lists the probes.
