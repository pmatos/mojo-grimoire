import VersoManual
import MojoGrimoire.Parse.ShownExtensions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which file sees the extensions of the library" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.strategyMethods MojoGrimoire.Parse.strategyMembers MojoGrimoire.Parse.moduleExtensions MojoGrimoire.Parse.declaringModule
*Definition: the methods that extensions give.* The module `std.testing.prop.strategy` and its
modules `simd_strategy`, `list_strategy` and `string_strategy` give the types of the
prelude a method `strategy`: the vectors, the lists, and the texts and code points, in this
order. A `String` also gets `ascii_strategy` and `utf8_strategy`. The first of these modules has the
methods of all, each of the others has its own. The package `std.testing.prop` and its module `runner`,
which declares `PropTest` and `PropTestConfig`, have none at first.
:::

:::readable MojoGrimoire.Parse.fileExtensions MojoGrimoire.Parse.givenExtensions MojoGrimoire.Parse.starredExtensions MojoGrimoire.Parse.resolveShown MojoGrimoire.Parse.resolveMember MojoGrimoire.Parse.resolvePath MojoGrimoire.Parse.headerPaths
*Rule: where such a method is seen.* A file has these methods only through its imports:

- `from M import *` gives it at any time what the module `M` has by then.
- `from M import x` gives it what `M` has and what the module that declares `x` has, once `x` is needed. A
  name `x` that a star brings gives it what the module that declares `x` has, and so does a name that `M` in turn
  imports: it counts for the file with the star, not for `M`.
- `import M` gives it nothing. Nor does `M.x`, which needs the name `x` in the file `M`.

In the main file a name is needed where the import of it stands, and a name that a star
brings where it is used. In any other file it is needed by the statements that come before in the
program, and by the signature of a function, the traits of a type or the type of a constant that
the program uses. A file that imports a name from another file gets what that file has by then.
:::

:::readable MojoGrimoire.Parse.ShownExtensions.take MojoGrimoire.Parse.ShownExtensions.ofLibrary
*Rule: a module that gets them.* A module also gets something when a file takes a name from it, by `from M import x`
once `x` is needed, or as `M.x`. A module of the library, such as `std.testing.prop`, has the methods of all
the types once a file has taken `Strategy` from it. Another file that needs any name of that module
later, or imports it with a star, has them too:

```
# main.mojo
from std.testing.prop import Strategy
from checks import check

def main() raises:
    check()

# checks.mojo
from std.testing.prop import Rng

def check() raises:
    var rng = Rng(seed=1)
    var numbers = Int8.strategy()
    print(numbers.value(rng))
```

Without the first line of `main.mojo`, `Int8` has no `strategy` here.
:::

:::readable MojoGrimoire.Parse.ShownExtensions MojoGrimoire.Parse.ShownExtensions.give MojoGrimoire.Parse.linkOr MojoGrimoire.Parse.conditionWords
*Definition: what has been needed.* The names of a program are gone through in the order in which its
files need them. In `a if c else b` the condition comes first. An import in a function counts in that function alone.
:::

:::readable MojoGrimoire.Parse.seenMark MojoGrimoire.Parse.seenMethod MojoGrimoire.Parse.seenMethod? MojoGrimoire.Parse.writtenMethod MojoGrimoire.Parse.namesStrategies MojoGrimoire.Parse.callsStrategy MojoGrimoire.Parse.strategyCalls MojoGrimoire.Parse.withStrategyCalls
*Definition: the name of a call.* A call of such a method carries which of the methods it sees, since the
type before the `.` is not known yet. Only a program that calls one, `.strategy(…)`, and names the package
`testing` needs this. These words in a comment, in a text or as other names mean nothing.
:::

```pins
MojoGrimoire.Parse.resolvePath 8382674311616037666

MojoGrimoire.Parse.resolveMember 12212878360958170887

MojoGrimoire.Parse.ShownExtensions.ofLibrary 4860563763532704405

MojoGrimoire.Parse.ShownExtensions.take 12345195785974858783

MojoGrimoire.Parse.headerPaths 17551387806251187679

MojoGrimoire.Parse.starredExtensions 2933235491566725359

MojoGrimoire.Parse.declaringModule 4122733282352459516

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

MojoGrimoire.Parse.fileExtensions 4299869828392490733

MojoGrimoire.Parse.ShownExtensions.give 4231827018453303925

MojoGrimoire.Parse.ShownExtensions 10259979629067550603

MojoGrimoire.Parse.resolveShown 10132121093083631098

MojoGrimoire.Parse.givenExtensions 15234662493036470522

MojoGrimoire.Parse.moduleExtensions 1541655527395580713

MojoGrimoire.Parse.strategyMembers 6577887526223051493

MojoGrimoire.Parse.strategyMethods 9297568172486331709
```
