import VersoManual
import MojoGrimoire.Parse.StaticSpans
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The long name of StaticString" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.staticSpans
*Rule: one type, two names.* `StringSpan[ImmStaticOrigin]` names the type `StaticString` wherever a program names a type, calls one
or uses one as a value:

```
var s: StringSpan[ImmStaticOrigin] = "ab"
print(StringSpan[ImmStaticOrigin]("ab") == s)
var words: List[StaticString] = [s]
```

The old name `StringSlice[ImmStaticOrigin]` is that type too. A program that declares one of these names itself gives it its own meaning.
:::

```pins

MojoGrimoire.Parse.staticSpans 5831955594893177998
```
