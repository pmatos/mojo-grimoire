import VersoManual
import MojoGrimoire.Parse.TextTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The struct of a static text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.staticSource MojoGrimoire.Parse.staticDecl
*Definition: `StaticString`.* A `StaticString` is a value that can be copied without
being asked for, compared, hashed and written, and `StaticString()` is empty. The
language orders two of them by `<`, but the type is not `Comparable`. A write gives its text.
`__int__` and `__float__` read it as a number, and raise when it is none.
:::

:::readable MojoGrimoire.Parse.codepointSource MojoGrimoire.Parse.codepointDecl
*Definition: `Codepoint`.* A `Codepoint` is a value that can be copied without being asked for,
compared and written. A write gives the text of its character, and `Int(c)` and
`c.to_u32()` its number.
:::

```pins
MojoGrimoire.Parse.staticSource 4955102766430129861

MojoGrimoire.Parse.staticDecl 16688951777459488098

MojoGrimoire.Parse.codepointSource 5566643127273994592

MojoGrimoire.Parse.codepointDecl 1187990304991230835

```
