# Current decisions: when a name's declaration is checked

This page continues [semantics.md](semantics.md) with names and the
declarations they lead to (#1597). The rule and its probes are in
[tests/sweep/names](../../tests/sweep/names/README.md),
[names-order](../../tests/sweep/names-order/README.md) and
[names-values](../../tests/sweep/names-values/README.md).

## The first error is chosen after the rejection

The rule says that a declaration is checked where something first needs it,
only as far as that use needs it, and otherwise at its own turn. The model
keeps its [type phase](semantics-error-order-types.md) (`checkTypes`), which
decides whether a program is accepted. Only when it rejects does
`MojoGrimoire.Check.resolveProgram` go through the declarations again in the
order of the rule, and the first error that it meets is the one reported
(`checkDecls`). If it meets none, the error of the type phase stands.

The alternative was to replace the type phase by the new order. Its order is
part of the statement of soundness and of the tests of many features, and what
is accepted does not depend on the order. So the new order has a module of its
own, and an accepted program pays nothing for it.

## What a use needs

`MojoGrimoire.Check.Need` lists the needs of each statement of a body, from
the types that inference gave its variables. A need is a name, a written type,
what a struct holds, or a member. Probes made for this step settled what the
rule left open:

- a value that a call returns needs nothing of its struct where it is stored,
  passed or thrown away with `_ =`, but it does as a statement alone;
- an argument needs what its struct holds only when a `var` parameter takes a
  copy or when it is converted: `g(s^)` does not, though `var t = s^` does;
- an element of a list or a tuple needs it always, and so do `len(xs)` and
  `xs[0]` of a list `xs` of that struct;
- a `List[S]` as a parameter needs what `S` holds only when the parameter is
  read, not when it is `var`, `mut`, `ref` or `out`;
- whether a struct meets its traits is asked after the bodies of all methods,
  not after its own members. An unmet `Comparable` is one of these.

A body that has an error is checked again, cut after its first statements, to
find the statement with the error by halving. So the needs of the statements
before it come first, then its own, then the error.

## Constants are checked by functions of their own

In the pass of `expand` that checks every declaration
([compile-time code](semantics-compile-time.md)), the check of a constant is a
function `checks()` of the program that is checked, and each use of the
constant calls it. So a constant is one more declaration of which a use needs
the check, and `Check.FirstError` runs that check inside the statement that
first calls it. `Check.Checks` tells it which of the functions are checks,
which parameter, result or field needs which of them, and the turn of one that
nothing has used (`Check.Turn`).

A default value other than a literal is checked as a constant is, and belongs to
the signature right after the type of its parameter (`Check.defaultPart`). One that
a trait gives belongs to the trait's method and to each struct that takes the
method. If nothing uses it, it has its turn among the members of the trait.

A wrong constant has no value. The call of its check stands where its value
would, so an error is reported at the first use and hides what the use itself
would be wrong for.

A constant that needs itself through a field, as in
`comptime D = S.N` beside a field `Array[Int, D]` of `S`, is found only by the
order of the rule. So a program that has compile-time code goes through that
order even when it is accepted, and is rejected when the order meets a cycle.

The alternative was to sort the constants before the check. No fixed order
gives the first error, since a constant may be needed in the middle of a
statement or between two parameters.

## Names of types, functions and modules as values

The name of a type `T` is read as a call `AnyStruct[T]()` of a hidden struct with
no fields, methods or traits, which inference declares when a program first uses
such a value (`MojoGrimoire.Core.typeValueDecl`). A module's name is read the same
way under a hidden name. So every later step sees a value of an ordinary struct,
and the class of the error follows from the rules for any struct that lacks what
the use needs. Only a few uses look at the name behind the type: an operator that
`T` itself has (`lackedMethod`), a member or a subscript (`lackedError?`), the
value of a `var` (`typeAsValue`) and the comparison of two types
(`typeComparison`).

A generic type without its parameters is written `List[_]` in that name
(`openTypeName`), and one with them by its text. Such a type fits less than a
complete one, which the few uses that tell them apart ask with `openTypeValue?`.

The alternative was a new kind of expression for these names. Every step of the
model would then have needed a case for it, all of them the case of a value with
no methods.

The name of several functions becomes the one whose type fits the function type
expected, in inference. When none is chosen it keeps a mark
(`ambiguousName`), and the use decides which class the error has. An operator and a
subscript decide it by the methods of the other operand (`Parse/Unsettled`).

A generic function with its type arguments written, `ident[Int]`, becomes a function
value named like the instance that a call of it runs (`Parse/GenericValues`), so the
rounds that declare instances find it too. A function type as a type argument is named
by its text, `gen[def(Int) thin -> Int]`, as the name of an instance is all that later
steps see (`MojoGrimoire.Check.functionOfKey?` reads it back). The alternative, a table
of the types beside the names, would need every step that makes a name to fill it.

## Names declared again in one file

A program that declares a name of the prelude, or gives a block a name that an
outer one has, needs each use to mean the nearest declaration before it. The
model already has a pass that does this, for
programs of several files ([modules](../../tests/sweep/modules/README.md)): it
gives each declaration a name of its own. So a program of one file that declares a name again goes through
it as well (`MojoGrimoire.Parse.needsOwnNames`), and a repeated name is found
there, before inference. Any other program of one file is read as before.

Rejected: that pass for every program. It reads the text one more time, and the
printed names of a program would then all depend on it.

## The names of the library

An import of a name that a package lacks is an error, while an import of one
that the model lacks is outside the subset. To tell the two apart the model
lists the names and the modules of every package
(`MojoGrimoire.Parse.LibraryNames`), about 1,000 words. They come from the
completions of the language server, and each was checked with the compiler, as
were the names of all other packages ([names](../../tests/sweep/names/README.md),
point 5). A move of the reference version needs the list made again.

Rejected: listing the names of the modules inside the packages too, such as
`std.math.math`. The server gives them with what each module imports, private
names included, and few programs name such a module. So a name taken from one is
outside the subset.

## Names declared twice

A constant or a parameter in brackets that repeats a member of its struct is
found where a repeated field is. So the pass over compile-time code writes the
repeated name into the struct as two fields, and the check of fields finds it
at its moment. In a trait, which has no such moment, it is a check with a turn of
its own (`Turn.twice`).

## Known differences

- A constant that is a field declared twice, `comptime C = S.x`, or a use of a
  struct with parameters in brackets one of which repeats a member, reports the
  later error first when the repeated name is a parameter (`twice_ct_use_p*`,
  `twice_use_val_before_p*`).

- Two overloads that differ only in the size of an array, where a constant
  gives the size, are one declaration too many (`duplicate`).
- Overloaded static methods are one declaration too many as soon as one is
  called (`duplicate`, `choice_static_1`).
- A trait whose method has a constant in its signature is not compared with a
  struct that lacks the method (`constant_trait_size`).
- A call that gives no value, stored in an `Optional`, is not among the needs.
- An overloaded function's name as the right operand, or as an element of a tuple
  or an argument of `max`, is given the other class of `ambiguousCall` and
  `typeMismatch` or `noMatchingInit` (`fnover_add`, `value_w8`).
- A call through a type's name of a method of `Int` or `String` is
  `unknownAttribute` (`value_v3`, `more_19`).
