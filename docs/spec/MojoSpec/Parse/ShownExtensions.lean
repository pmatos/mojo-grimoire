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

:::readable MojoGrimoire.Parse.seenMark MojoGrimoire.Parse.seenMethod MojoGrimoire.Parse.seenMethod? MojoGrimoire.Parse.writtenMethod MojoGrimoire.Parse.namesStrategies MojoGrimoire.Parse.callsStrategy MojoGrimoire.Parse.strategyCalls MojoGrimoire.Parse.withStrategyCalls
*Definition: the name of a call.* A call of such a method carries which of the methods it sees, since the
type before the `.` is not known yet. Only a program that calls one, `.strategy(…)`, and names the package
`testing` needs this. These words in a comment, in a text or as other names mean nothing.
:::

```pins
MojoGrimoire.Parse.withStrategyCalls 12172308046373006409

MojoGrimoire.Parse.strategyCalls 46689979165471305

MojoGrimoire.Parse.callsStrategy 5957799324284047557

MojoGrimoire.Parse.namesStrategies 2004443833888625937

MojoGrimoire.Parse.writtenMethod 122437926474531442

MojoGrimoire.Parse.seenMethod? 6323221091388231515

MojoGrimoire.Parse.seenMethod 12911592533473709997

MojoGrimoire.Parse.seenMark 8263116074130728386

MojoGrimoire.Parse.conditionWords 13827614264304806294

MojoGrimoire.Parse.linkOr 16915594433710802935

MojoGrimoire.Parse.fileExtensions 12170466264010034312

MojoGrimoire.Parse.ShownExtensions.give 4231827018453303925

MojoGrimoire.Parse.ShownExtensions 10929691530100009413

MojoGrimoire.Parse.headerWords 1633876179174744365

MojoGrimoire.Parse.resolveShown 5161377725897044420

MojoGrimoire.Parse.givenExtensions 4895124308497092277

MojoGrimoire.Parse.starExtensions 12638653599966737910

MojoGrimoire.Parse.declaringExtensions 8619917156149454818

MojoGrimoire.Parse.moduleExtensions 1528064059116114358

MojoGrimoire.Parse.strategyMembers 6577887526223051493

MojoGrimoire.Parse.strategyMethods 9297568172486331709
```
