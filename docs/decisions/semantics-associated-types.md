# Current decisions: what traits ask for and give

This page continues [semantics-compile-time.md](semantics-compile-time.md) with
the members that a trait asks for, default methods, combined traits and methods
with type parameters (#2057). The rules and their probes are in
[tests/sweep/associated-types](../../tests/sweep/associated-types/README.md),
[tests/sweep/trait-inheritance](../../tests/sweep/trait-inheritance/README.md)
and [tests/sweep/generic-methods](../../tests/sweep/generic-methods/README.md).

## Nothing of them is left when the program runs

A program that uses any of these is one with compile-time code
(`MojoGrimoire.Comptime.usesComptime`), and `MojoGrimoire.Comptime.expand`
gives one without. Each struct then has the defaults of its traits as methods of
its own, each member is its value, and each method with type parameters is one
method for every set of types that a call gives it. The later chapters of the
model see ordinary structs and methods.

## A member that is only promised

Generic code knows of `T.E` what the traits of `T` say. So in the pass that
checks each declaration once, `T.E` is an archetype of its own, bounded by all
that these traits ask for, and `T.k` an unknown value
(`MojoGrimoire.Comptime.promised`). A trait that gives a value and no type fixes
the member, and generic code knows it.

`Self` in a trait is an archetype too, with the trait as its one bound. The body
of a default method is checked as a function that takes it, once, where the
trait stands, and is not checked again in the structs that take the default.

Rejected: checking the body in each struct. The compiler reports an error in a
default that no struct takes.

## A default is one more method

A struct takes a default as it takes an overload: unless it has a method for
the same calls (`MojoGrimoire.Comptime.offeredDefaults`). Whether two methods
are for the same calls is asked of the types, not of their names, so
`Self.E` and `Int` are the same where `E` is `Int`
(`MojoGrimoire.Comptime.settledType`).

A method for the same calls with another result stands beside the default. A
call through the trait takes the default then, and any other call is ambiguous.
That needs two methods that only the way of calling tells apart, which no struct
of the model has. Such a program is outside the subset when it calls a method of
that name (`MojoGrimoire.Comptime.hidesDefault`).

## Traits that disagree

`P & Q` may promise a method twice. The two are one if they have the same
parameters and the same result, where a member of `Self` is that of the trait
that declares it (`MojoGrimoire.Comptime.Offered.agree`). Otherwise the method is
left out of the type parameter, and a call of it is `ambiguousCall`
(`MojoGrimoire.Comptime.writeBounds`).

Traits that declare one member with different types are `duplicate`. The error is
found where the member is used, or after all others where something only names
the type that has both (`MojoGrimoire.Comptime.declaredBounds`).

## Initializers with parameters

A struct has one last initializer, which a call falls back to, and any number of
earlier ones. The copies of an initializer with type parameters have to stand
between them, although nobody knows how many there will be. So each written one
becomes an earlier one, and the last place goes to an initializer that takes a
value of a type that no program can name
(`MojoGrimoire.Comptime.withOpenInits`).

## What waits

- What a method of a trait gives is an `E` as that trait declares it, so
  `print(x.f())` needs `Writable` in the bound that the trait of `f` has. The
  model takes the bounds of all traits (`pv_*`, `at_two_order`).
- A literal does not convert to `T.E`, even where the trait fixes it as `Int`
  (`at_const`, `ct_opaque_*`).
- Two traits that bound one member differently, of which the struct takes the
  value from the other: the compiler loses the value, which is a likely bug
  (`issue-2057-bound-loses-value`). The model keeps it.
