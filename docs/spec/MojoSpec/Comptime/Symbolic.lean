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
Those of the default values of a trait's method stand with the method:
they are found where something first uses it, and otherwise after the errors of
all functions and of what each struct holds.
A constant to which a trait gives a value has its error among the members of
the trait, where it stands. The conditions in the head of a struct have theirs
where the struct stands, before those of its members.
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

MojoGrimoire.Comptime.plainSignature 10899265003557190965

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 12298040664626846242

MojoGrimoire.Comptime.declareOwn 15308974688058184696

MojoGrimoire.Comptime.withInits 1069927226279221716

MojoGrimoire.Comptime.expand 14488429180807728529

MojoGrimoire.Comptime.destroyed 5496168256922207443

MojoGrimoire.Comptime.forgetting 118286320386605829
```
