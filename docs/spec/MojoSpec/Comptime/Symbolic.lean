import VersoManual
import MojoGrimoire.Comptime.Symbolic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checking declarations: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ordered
*Definition: the order of the errors.* Errors are found in the order of the file.
:::

:::readable MojoGrimoire.Comptime.forgetting MojoGrimoire.Comptime.declaredConstants MojoGrimoire.Comptime.declaredPromises MojoGrimoire.Comptime.destroyed
*Rule: constants of a declaration.* The type of every constant is checked,
used or not. A struct with a trait must have each constant that the trait
promises without a value, of the type that it promises, or it is
`traitConformance`. `Iterable` promises `IteratorType` and asks for the method
`__iter__`, `IterableOwned` for `IteratorOwnedType` and `__iter__`, and `Iterator`
for `Element` and `__next__`. A field whose type is a parameter, or a list or an array of
it, needs a bound that says how
to destroy it, such as `Deinitable`. In a program of several files, a use of a
constant reaches what its value calls, wherever else the constant is used.
:::

:::readable MojoGrimoire.Comptime.plainSignature MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.declareOwn MojoGrimoire.Comptime.withInits MojoGrimoire.Comptime.declared
*Definition: the program that is checked.* Each declaration is checked once,
whether or not anything calls it, with each type parameter as an archetype and
each other parameter as an unknown value. A call sees only the signature of what
it calls, so an error in a body is reported once, where it stands, and never for
a call. An initializer with parameters in brackets is checked in the same way. One
that repeats another, or the one that `@fieldwise_init` gives, is `duplicate`.
:::

```pins
MojoGrimoire.Comptime.ordered 9259780124573370634

MojoGrimoire.Comptime.declaredConstants 10096530892992035157

MojoGrimoire.Comptime.declaredPromises 18443623637932189515

MojoGrimoire.Comptime.plainSignature 10899265003557190965

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 12165563212664941712

MojoGrimoire.Comptime.destroyed 5496168256922207443

MojoGrimoire.Comptime.forgetting 118286320386605829

MojoGrimoire.Comptime.declareOwn 15308974688058184696

MojoGrimoire.Comptime.withInits 11386474055318177060
```
