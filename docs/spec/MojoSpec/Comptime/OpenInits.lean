import VersoManual
import MojoGrimoire.Comptime.OpenInits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers with parameters of their own: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.noValueMark MojoGrimoire.Comptime.closedInit MojoGrimoire.Comptime.initKey MojoGrimoire.Comptime.openInit? MojoGrimoire.Comptime.withOpenInits
*Rule: initializers with parameters.* An initializer may have parameters in
brackets, `def __init__[T: Writable](out self, x: T)`, before or after others.
It is one initializer for each set of values that calls give these, and each
is one of the overloads that a call chooses among. A struct whose only
initializers have parameters is made by a call that fits one of them and by no
other.
:::

```pins
MojoGrimoire.Comptime.noValueMark 9381446355930705206

MojoGrimoire.Comptime.closedInit 17745340639541088527

MojoGrimoire.Comptime.initKey 12280348078170681744

MojoGrimoire.Comptime.openInit? 11609249119011797908

MojoGrimoire.Comptime.withOpenInits 12592934259196353280
```
