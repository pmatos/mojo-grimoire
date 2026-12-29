import VersoManual
import MojoGrimoire.Elab.BlockScope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reference bindings in scope" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.OriginStep MojoGrimoire.Elab.Origin
*Definition: origins.* An origin of a reference has a place that the
reference points to, or to something inside, and the steps that the program
writes to get there: a field, or an element of a list. An element of an array
is no step. With `ref r = self.a`, the origin `r.n` has the place `self.a.n`
and the steps `a` and `n`. The two differ when a call returns a reference: it
may point to any part of the places that its origin names, so its origins
are whole, and a part of it has the whole place. If
`wv(ref self) -> ref [self] V` returns `self.v`, then `self.wv().b` has the
place `self` and the step `b`.
:::

:::readable MojoGrimoire.Elab.BlockTable.sameOrigin MojoGrimoire.Elab.BlockTable.compareLists MojoGrimoire.Elab.BlockTable.sameAliases MojoGrimoire.Elab.BlockTable.sameBinds MojoGrimoire.Elab.BlockTable.sameTargets MojoGrimoire.Elab.BlockTable.sameTypes MojoGrimoire.Elab.BlockTable.Scope
A reference origin records a place, its steps and whether the
origin is whole. Two lists of bindings agree when their names
and values agree in order, including every repeated entry. A
scope keeps separate bindings for aliases, origins, direct targets
and types. Preparing any of these for lookup leaves the scope
unchanged.
:::

```pins
MojoGrimoire.Elab.OriginStep 13585085015584802815

MojoGrimoire.Elab.Origin 10138257175113876608

MojoGrimoire.Elab.BlockTable.sameOrigin 14944253928519108814

MojoGrimoire.Elab.BlockTable.compareLists 18101727414874112104

MojoGrimoire.Elab.BlockTable.sameAliases 15969517942166553280

MojoGrimoire.Elab.BlockTable.sameBinds 17880103238842021852

MojoGrimoire.Elab.BlockTable.sameTargets 3245922249910696443

MojoGrimoire.Elab.BlockTable.sameTypes 16104521008237246303

MojoGrimoire.Elab.BlockTable.Scope 12156796364140597558
```
