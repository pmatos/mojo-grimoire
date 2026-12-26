import VersoManual
import MojoGrimoire.Parse.NamedMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods that return references as values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.namedMethod MojoGrimoire.Parse.referenceMethods MojoGrimoire.Parse.withMethodNames MojoGrimoire.Parse.withNamedMethods
*Rule: a method that returns a reference, by its name.* `S.part` is a function whose first parameter is the
receiver, with the convention of `self`:

```
struct S:
    var n: Int

    def part(mut self) -> ref[self.n] Int:
        return self.n

def bump(mut s: S):
    var h = S.part
    h(s) += 1
```

The method must be the only one of its name in the struct, and neither it nor the struct may have parameters in
brackets.
:::

```pins
MojoGrimoire.Parse.namedMethod 12398109756508876098

MojoGrimoire.Parse.referenceMethods 1663807383538427107

MojoGrimoire.Parse.withMethodNames 10734828876051641934

MojoGrimoire.Parse.withNamedMethods 4040670887265843019
```
