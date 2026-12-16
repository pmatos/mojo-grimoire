import VersoManual
import MojoGrimoire.Elab.CopyDrops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Copies before late getters" =>

:::moduleDocs
:::

In `gv(y, x[0])`, suppose `gv` takes its first argument by `var`
and the type of `x` declares a setter. If the copy is the last use of
`y`, the original dies before the getter runs. The copy lives on in
`gv`. Without a setter, the getter runs as the argument is evaluated,
before the original dies.

:::readable MojoGrimoire.Elab.loadsGetter MojoGrimoire.Elab.beforeFirst
A subscript read late can supply an operand directly, through a
temporary or inside a literal. If its index also calls a late getter,
the innermost getter runs first. The originals due for destruction
pass to that first getter.
:::

:::readable MojoGrimoire.Elab.copyInputs MojoGrimoire.Elab.copyGroups MojoGrimoire.Elab.copyDrops
A method taking its receiver by value may copy it first. A call may
copy arguments into `var` parameters, or into those struct fields of a
`@fieldwise_init` construction that `MojoGrimoire.Check.copiedField`
selects. Consider these copies in operand order,
from the right for a reflected operator,
counting each source at its last copy. The next late getter releases
the originals in that order. A literal that copies a place as it is
built counts as such a copy. In `f(x[0], y, z[0])` a last copy of `y`
therefore ends its lifetime between the two getters. The receiver of a
getter must survive its call. An index passed by value need only survive
the read of that index. A getter that still needs a copied source
releases it at its own last use, even in a nested index. A later use,
including a plain argument read
after the getters, keeps the source alive. Only originals that would
otherwise die on entry to the call may die at a getter.
:::

:::readable MojoGrimoire.Elab.copyDrops_nil MojoGrimoire.Elab.beforeFirst_excludes MojoGrimoire.Elab.copyDrops_excludes
If there are no originals to release at entry, none pass to a getter.
A slot excluded from destruction at call entry is excluded from all
these earlier releases. Passing releases to a nested getter also
preserves the exclusion.
:::

```pins
MojoGrimoire.Elab.loadsGetter 12160027439382881829

MojoGrimoire.Elab.beforeFirst 15679191578967543852

MojoGrimoire.Elab.copyInputs 14765781207415157130

MojoGrimoire.Elab.copyGroups 7949886783237421871

MojoGrimoire.Elab.copyDrops 12746599603933944818

MojoGrimoire.Elab.copyDrops_nil 15015801302710908953

MojoGrimoire.Elab.beforeFirst_excludes 10890311514765748371

MojoGrimoire.Elab.copyDrops_excludes 4494808213209662577
```
