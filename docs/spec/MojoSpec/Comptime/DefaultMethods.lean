import VersoManual
import MojoGrimoire.Comptime.DefaultMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default methods: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Default MojoGrimoire.Comptime.sameCall MojoGrimoire.Comptime.offeredDefaults
*Rule: default methods.* A struct has each method that one of its traits gives
with a body, unless it has a method of its own for the same calls: one of the
same name whose parameters have the same types, or one with as many
parameters in brackets. So a default stands as an overload beside methods of
its name with other parameters. In it, `Self` is the struct, and what it calls
is what the struct has.
:::

:::readable MojoGrimoire.Comptime.Default.clash MojoGrimoire.Comptime.asDeclared MojoGrimoire.Comptime.libraryDefaults MojoGrimoire.Comptime.doubleDefaults MojoGrimoire.Comptime.takingInit MojoGrimoire.Comptime.withDefaults
*Rule: two defaults.* When two traits of a struct give a method for the same
calls, and the struct has none of its own there, it is `traitConformance`. It is
no matter whether one trait inherits the other, or whether the bodies are
alike. Some traits of the library give methods too, as `Writable` gives `write_to`
and `Equatable` gives `__eq__`, and they count as any other. One default that comes by two ways is one. The default values and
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

MojoGrimoire.Comptime.offeredDefaults 13774697388283255226

MojoGrimoire.Comptime.Default.clash 14135939091092492721

MojoGrimoire.Comptime.asDeclared 12469670645233318609

MojoGrimoire.Comptime.doubleDefaults 14012759468517337864

MojoGrimoire.Comptime.withDefaults 4521279708457946734

MojoGrimoire.Comptime.takingInit 6558382003124681821

MojoGrimoire.Comptime.libraryDefaults 5179402102858998270

MojoGrimoire.Comptime.ambiguousDefaults 17429412557377867416
```
