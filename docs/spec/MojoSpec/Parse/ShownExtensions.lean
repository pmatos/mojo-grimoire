import VersoManual
import MojoGrimoire.Parse.ShownExtensions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which file sees the extensions of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.strategyMethods MojoGrimoire.Parse.strategyMembers MojoGrimoire.Parse.moduleExtensions MojoGrimoire.Parse.declaringExtensions
*Definition: the methods that extensions give.* The module `std.testing.prop.strategy` and its
modules `simd_strategy`, `list_strategy` and `string_strategy` give the types of the
prelude a method `strategy`: the vectors, the lists, and the texts and code points, in this
order. A `String` also gets `ascii_strategy` and `utf8_strategy`. The first of these modules has the
methods of all, each of the others has its own.
:::

:::readable MojoGrimoire.Parse.starExtensions MojoGrimoire.Parse.givenExtensions MojoGrimoire.Parse.resolveShown MojoGrimoire.Parse.headerWords
*Rule: where such a method is seen.* A file has these methods only through its imports:

- `from M import *` gives it what the module `M` has, at once.
- `from M import x`, or a name `x` that a star brings, gives it what `M` has and what the module
  that declares `x` has, once `x` is needed.
- `import M` gives it nothing.

In the main file a name is needed where the import of it stands, and a name that a star
brings where it is used. In any other file it is needed by the statements that come before in the
program, and by the signature of a function, the traits of a type or the type of a constant that
the program uses. A file that imports a name from another file gets what that file has by then.
:::

:::readable MojoGrimoire.Parse.ShownExtensions MojoGrimoire.Parse.ShownExtensions.give MojoGrimoire.Parse.fileExtensions MojoGrimoire.Parse.linkOr MojoGrimoire.Parse.conditionWords
*Definition: what has been needed.* The names of a program are gone through in the order in which its
files need them. In `a if c else b` the condition comes first. An import in a function counts in that function alone.
:::

:::readable MojoGrimoire.Parse.seenMark MojoGrimoire.Parse.seenMethod MojoGrimoire.Parse.seenMethod? MojoGrimoire.Parse.writtenMethod MojoGrimoire.Parse.namesStrategies
*Definition: the name of a call.* A call of such a method carries which of the methods it sees, since the
type before the `.` is not known yet.
:::

```pins
```
