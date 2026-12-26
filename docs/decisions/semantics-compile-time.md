# Current decisions: compile-time code

This page continues [semantics.md](semantics.md) with constants, parameters
in brackets, `where`, the statements `comptime if`, `for` and `assert`, and
structs and traits with such members (#1814). The rule and its probes are in
[tests/sweep/comptime](../../tests/sweep/comptime/README.md) and the three
folders that it names.

## A program without it takes its place

The rule says that compile-time code does what the same code would do at run
time, and that its results are values in the program. So the model has no
second semantics for it. `MojoGrimoire.Comptime.expand` takes the program as
parsed and gives one without compile-time code, which then goes through
inference, the checks, elaboration and the interpreter as any program does. A
constant is computed by running a program that prints nothing and gives its
value (`MojoGrimoire.Comptime.Evaluate`).

The alternatives were to add parameters and constants to the core language, or
to expand after inference. The first would have changed every pass and the
soundness statement. The second would need types for code whose types depend
on values not known yet. A program with no compile-time code does not go
through `expand`.

In a program of several files `expand` takes the joined program, so a constant
of another file is one like any other.

## Checked once, then copied

`expand` goes through the program twice.

1. Every declaration is checked once, called or not. A parameter that is a
   type is an archetype, as for a
   [generic function](semantics-struct-traits.md), and one that is a value is
   a variable of unknown value. Whether two such values are the same, and
   whether a condition is known, is told by their normal forms
   (`MojoGrimoire.Comptime.Norm`). The errors of the types and paths come from
   the ordinary checks of that program.
2. From `main`, each function or struct that is reached is copied once for
   each set of values. The errors that need the values come from here, in the
   order of point 11 of the rule.

What the first pass finds known decides a branch in the second, so a
condition counts as known or not in the same way in both.

## Constants of a block

A block may declare any constant that a file may. One with parameters,
`comptime M[n: Int] = e`, becomes a constant of the source program under an owner
that no program can name (`MojoGrimoire.Comptime.addFamily`), and its name in the
block stands for that one with the names around it. So one piece of code
gives every constant with parameters its values.

`comptime (a, (b, _)) = e` is read as several constants: one that is the whole
tuple, one for each part, and one under a name of its own for each `_` and each
part that is a tuple itself (`MojoGrimoire.Parse.constParts`). The alternative, a
pattern in the declaration, would have reached every pass that looks a
constant up by its name.

## A constant is made last in a call

In `two(C, g())` the constant `C` becomes a value after `g()` has run. The
expansion writes such a call with its arguments in the order they are made and
gives their turns, as for [keyword arguments](semantics-keyword-arguments.md).
[Default values](semantics-default-values.md) are made at the same time.

## The name that a struct writes

`print(Box(1))` writes `Box[SIMD[DType.int, 1]](x=1)`, but the copy of `Box`
is a struct with a name of its own, `Box__v1`. So the program that `expand`
gives says for each copy the name that it writes, in `Program.shown`, which
`Writable`'s default and `repr` read. The alternative was a field in the
declaration of a struct, which nearly every test of the checks builds by hand.
The names of the program's files are in `Program.modules`, because a struct
deep in such a name says its file. When a parameter has no text in the model,
such as a list, a program that would write it is outside the subset.

## A parameter declared `Some[K]`

A function with a parameter `x: Some[K]` goes through `expand` as one with a
type parameter that only the argument gives. `Some[Writer]` does not
([writers](semantics-writers.md)).

## Types with open parameters

`P[3, _]` is a declaration with fewer parameters open, so that is what the
expansion makes of it (`Meaning.family`): the name, the values that brackets
have given so far, and the parameters that take their default values. More
brackets add to it, and it becomes a type when nothing is open.

As the type of an argument, each open parameter becomes one of the function,
under a name that no program can write (`MojoGrimoire.Comptime.withOpened`). This
is a change of the source program before anything is checked, so inference,
overloads and the check of the body treat it as `def f[b: Int, //](x: P[3, b])`.
The alternative, a type with holes that each pass knows, would have touched every
pass that compares types. A function inside another changes in the same way, when
expansion comes to it: only there is it known what the constants of the block are.

The type of a variable is completed from its first value in the expansion. Only
a bare `List`, `Array`, `SIMD` or `Scalar` stays with inference
(`MojoGrimoire.Parse.bareDecl`), which did that before, also in programs without
compile-time code. The library's generic types are a table of names with their
parameters and bounds (`MojoGrimoire.Comptime.openLibrary`): a new collection needs
a line there. The rule is in
[tests/sweep/open-types](../../tests/sweep/open-types/README.md).

`Tuple[*Ts]` is written as a type applied to the pack `*Ts`
(`MojoGrimoire.Parse.packedTypes?`), so a bare `Tuple` opens to it as any other
type of the library. The pass that knows no arguments has one archetype for each
index that the function uses (`MojoGrimoire.Comptime.packIndices`), and an index
of the tuple is looked up by its text.

## Code generic over number types

In `def f[dt: DType](x: Scalar[dt])` the first pass needs a type for `x`. It is
a number type of its own, `IntKind.param`, one for each value of `DType` that is
not known, `Scalar[wide(dt)]` included. So the checks and the inference of
numbers work on it as they are, and each says where such a type differs: it
takes literals with a fraction, and has every operation that some number type
has. The alternative was a struct that only its bounds describe, as for a type
parameter `T: K`, which would repeat each rule of the numbers. No value of such
a type is ever made, since the second pass has a known type in each copy.

In the running program `DType` is a struct written in Mojo
(`MojoGrimoire.Parse.dtypeSource`), added to a program that uses it as a type
or a value. Its one field holds the number that the compiler keeps, because the
hash shows it. A `DType` in brackets stays a name, as before.

## Classes of error

The errors that only compile-time code has are five classes
([the classes](conformance-classes-comptime.md)).

## Copies in generic code

The compiler settles copies and moves of generic code once, before it knows the
types, and so it copies a value of a type parameter at its last use, where the same
code for a known type moves it (point 8 of
[generic-structs](../../tests/sweep/generic-structs/README.md)). The functions of
the program that runs no longer say which types were parameters. So the first
pass, which reads each declaration with its parameters unknown, notes the
variables of such types, and the program carries them for each function
(`MojoGrimoire.Core.Program.copied`). Elaboration treats them as it does a type whose
copy is a bit copy (`MojoGrimoire.Elab.copiedAt`). A program whose only
compile-time code is type parameters does not go through these passes. Its
declarations keep the archetypes of the parameters, which tell the same
(`MojoGrimoire.Parse.withGenericCopies`).

Rejected: writing `x.copy()` for them in the second pass. Which arguments are
copied is known only once overloads are chosen, which comes later.

## Time

The pass asks for the types of many expressions: about 1,500 for one import
of Lojok. Each is the body of a function beside the declarations read so far.
Inferring the whole program for each took more than a minute for a file of
Lojok, so what inference makes of the declarations is kept from one
expression to the next (`MojoGrimoire.Parse.Ready`) while their signatures
stay the same, and only the new function is inferred.

## What waits

- The names of a declaration's copies, such as `f__v1`, show in the
  declaration that a rejection names.
- A construct outside the subset is reported at the line of the first
  compile-time code of the file, since a copy has no line of its own.
- The probes left in the four folders' `behind.json` need other features,
  such as constants that hold a `Dict` or a `Set` (#1689) and types as values
  (#1597).
- A copy is checked again with all other copies, so the time grows faster than
  the length of a long program.
