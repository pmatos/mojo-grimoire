import VersoManual
import MojoGrimoire.Comptime.DefaultMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default methods: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Default MojoGrimoire.Comptime.sameCall MojoGrimoire.Comptime.standsFor MojoGrimoire.Comptime.offeredDefaults
*Rule: default methods.* A struct has each method that one of its traits gives
with a body, unless a method of its own stands for it. That is a method for the same
calls: one of the same name whose parameters have the same types, or one with as many
parameters in brackets. It also gives the same result, raises only if the default does, asks
no more traits of its type parameters, and takes each value as the default does or only
reads it. A method of an extension stands for no default. A default for which no method stands is one more overload. In it, `Self` is the struct, and what it calls
is what the struct has.
:::

:::readable MojoGrimoire.Comptime.Default.clash MojoGrimoire.Comptime.Default.same MojoGrimoire.Comptime.libraryDefaults MojoGrimoire.Comptime.Default.libraryClash? MojoGrimoire.Comptime.asDeclared MojoGrimoire.Comptime.doubleDefaults MojoGrimoire.Comptime.takingInit MojoGrimoire.Comptime.withDefaults
*Rule: two defaults.* When two traits of a struct give a method for the same
calls, and the struct has none of its own there, it is `traitConformance`. It is
no matter whether one trait inherits the other, or whether the bodies are
alike. Two that give different types are two methods. A default of the program clashes in
the same way with one of the library: `write_to` and `write_repr_to` of `Writable`,
`__hash__` of `Hashable`, and the comparisons that `Equatable` and `Comparable` give, and `copy` of `Copyable`. One default that comes by two ways is one. The default values and
decorators of a default come with it. An initializer with a body in a trait is
a default too. What dies in the body of a default is looked at in its trait
alone, where `Self` has only what the trait gives.
:::

:::readable MojoGrimoire.Comptime.ambiguousDefaults
*Rule: a default with another result.* A default takes the same arguments as a method
of the struct, or as a default of another trait, but has another result. Both stand then, and
a call on the struct cannot choose: `ambiguousCall`. A call in generic code finds the one that
the bound asks for.
:::

```pins
MojoGrimoire.Comptime.Default 4813252636699294835

MojoGrimoire.Comptime.sameCall 9043812740385480993

MojoGrimoire.Comptime.offeredDefaults 12598845507292655052

MojoGrimoire.Comptime.Default.clash 14135939091092492721

MojoGrimoire.Comptime.asDeclared 12469670645233318609

MojoGrimoire.Comptime.doubleDefaults 7922879467337443643

MojoGrimoire.Comptime.withDefaults 3929001578942057114

MojoGrimoire.Comptime.takingInit 6558382003124681821

MojoGrimoire.Comptime.libraryDefaults 16516284707826328690
MojoGrimoire.Comptime.ambiguousDefaults 17429412557377867416
MojoGrimoire.Comptime.standsFor 802957096621890973
MojoGrimoire.Comptime.Default.same 6231730815031418049
MojoGrimoire.Comptime.Default.libraryClash? 367232933939098395
```
