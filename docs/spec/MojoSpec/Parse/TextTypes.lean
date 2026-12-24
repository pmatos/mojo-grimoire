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

:::readable MojoGrimoire.Parse.templateSource MojoGrimoire.Parse.templateDecl
*Definition: the type of a t-string.* A `TString` can be moved and written, and not
copied. As a value it holds its text, and a write gives that text. One
that a variable holds has the parts of the t-string in variables of its own, which a
write of it reads, so a later change of a hole's variable shows.
:::

```pins

MojoGrimoire.Parse.staticSource 3343061044290943590

MojoGrimoire.Parse.staticDecl 16688951777459488098

MojoGrimoire.Parse.codepointSource 3587148620324204725

MojoGrimoire.Parse.codepointDecl 1187990304991230835

MojoGrimoire.Parse.templateSource 12547528116417613887

MojoGrimoire.Parse.templateDecl 3284795153716970983
```
