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

:::readable MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.declareOwn MojoGrimoire.Comptime.withInits MojoGrimoire.Comptime.declared
*Definition: the program that is checked.* Each declaration is checked once,
whether or not anything calls it, with each type parameter as an archetype and
each other parameter as an unknown value. A call sees only the signature of what
it calls, so an error in a body is reported once, where it stands, and never for
a call. The body of a default method is checked once too, where the trait stands,
with `Self` as a type of which only the trait is known. The type of a parameter may be a struct that is declared further down. An initializer with parameters in brackets is checked in the same way. One
that repeats another, or the one that `@fieldwise_init` gives, is `duplicate`, but one of an extension
repeats only those of the same extension.
:::

```pins
MojoGrimoire.Comptime.ordered 9259780124573370634

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.declared 18390584059806765324

MojoGrimoire.Comptime.declareOwn 3819998979845559866

MojoGrimoire.Comptime.withInits 2866223238068384875
```
