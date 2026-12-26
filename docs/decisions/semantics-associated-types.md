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

A method for the same calls that does not fit the promise of the trait stands beside
the default: one with another result, one that raises where the default does not, one
that takes a value in another way, or one that asks more of its type parameters
(`MojoGrimoire.Comptime.standsFor`). The two are overloads. A call through the trait
takes the default (`MojoGrimoire.Comptime.throughTrait`), and any other call chooses
as among all overloads, so it is often ambiguous.

## Traits that disagree

`P & Q` may promise a method twice. The two are one if they have the same
parameters and the same result, where a member of `Self` is that of the trait
that declares it (`MojoGrimoire.Comptime.Offered.agree`). Otherwise the method is
left out of the type parameter, and a call of it is `ambiguousCall`
(`MojoGrimoire.Comptime.writeBounds`).

Traits that declare one member with different types are `duplicate`. The error is
found where the member is used, or after all others where something only names
the type that has both (`MojoGrimoire.Comptime.declaredBounds`).

## What the trait of a method knows

`x.f()` gives an `E` as the trait that declares `f` bounds it. Another trait of the
same type parameter may ask more of `E`, but not of what `f` gives, so
`print(x.f())` needs `Writable` in the bound that the trait of `f` has. The pass
records what is hidden this way (`MojoGrimoire.Comptime.hiddenBounds`), and rejects
the use that needs it.

A value of a type parameter does not have the members of its type:
`x.E` is `unknownAttribute`, while `T.E` and `type_of(x).E` name one
(`MojoGrimoire.Comptime.valueMember`).

This follows the value through a variable without a type and through a list, so
the scope remembers the bounds that each variable's value lacks
(`MojoGrimoire.Comptime.withSeen`).

## A type that generic code knows

With `comptime E = Int` in a trait, `T.E` is replaced by `Int` in the pass that checks
each declaration once, so that a value of one is a value of the other. What the
compiler does not do with `T.E` is refused where the type is still as
written: a literal that would convert to it, `T.E(3)`, and the methods of
`List[T.E]` that ask something of the elements
(`MojoGrimoire.Comptime.refuseFixed`, `MojoGrimoire.Comptime.refuseHeld`).

Rejected: an archetype of its own for such a member. Everything else that a
program does with `T.E` needs `Int`, and each such use would need a conversion.

## The library's `Iterator`

A bound `Iterator` puts the declaration of the trait, a text of the library, behind the
traits of the program (`MojoGrimoire.Comptime.withIteratorTrait`). Without such a
bound the trait stays a name, and the program needs no expansion.

## Which error comes first

Errors have turns (`MojoGrimoire.Check.Turn`), in the order in which the
declarations are looked at. The body of a default method has its turn after the
signature of the method, and what a
closure in a method asks for has the turn of the method's signature
(`MojoGrimoire.Comptime.turnInMethod`).

## A default initializer

A trait may give a body to `__init__`. A struct that has no initializer for the
same calls takes it as its last one
(`MojoGrimoire.Comptime.takingInit`), and the one that it wrote last becomes an
earlier one.

## What waits

- A list or an `Optional` of a member that a trait fixes has to be given away, and
  has no `==` and no `in` (`kn_l_drop`, `kn_l_eq`, `kn_optnone`).
- Generic code copies a value of a type parameter also at its last use, and never
  moves it (`at_loud`).
- An error in the body of a default initializer is not found.
- What a claim about the elements of an `Iterable` says where it is given on to
  another function or through `enumerate` (`ib_54`, `ib_55`), and iterators over an
  `Optional[T]` or a `List[T]` whose `T` cannot be copied (`ig_opt_4`,
  `ig_non_14`), #1945.
- Two traits that bound one member differently, of which the struct takes the
  value from the other: the compiler loses the value, which is a likely bug
  (`issue-2057-bound-loses-value`). The model keeps it.
