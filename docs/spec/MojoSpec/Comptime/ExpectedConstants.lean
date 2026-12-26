import VersoManual
import MojoGrimoire.Comptime.ExpectedConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members that an expected type may name" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.structsWith MojoGrimoire.Comptime.keepExpected MojoGrimoire.Comptime.callExpected
*Definition: what `.a` keeps in the program.* The type that `.a` is a member of is known only
once types are inferred. So the program that runs has the constant `a` of each struct
that declares one, and for `.a(x)` the method `a` of each. A constant whose value is an error is
not kept: its own declaration reports that.
:::

```pins

MojoGrimoire.Comptime.structsWith 2193227748385101881

MojoGrimoire.Comptime.keepExpected 11448218285048960407

MojoGrimoire.Comptime.callExpected 11838496369647381193
```
