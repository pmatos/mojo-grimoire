import VersoManual
import MojoGrimoire.Elab.EraseCopy
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.EraseCopy`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Erasing the copies of a cleanup: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.eraseCopy MojoGrimoire.Elab.eraseCopy_none
*Definition.* The copies of a cleanup differ only in what they destroy. With
their drops erased they are the same block, and that one block stands for all
of them.
:::

:::readable MojoGrimoire.Elab.wayOf_elabWrapped MojoGrimoire.Elab.wayOf_elabExpr
*Lemma.* Making the condition of an `if` explicit neither adds nor removes
the name of a way.
:::

```pins

MojoGrimoire.Elab.eraseCopy 10188790572425612564

MojoGrimoire.Elab.eraseCopy_none 9430492933394354919

MojoGrimoire.Elab.wayOf_elabWrapped 16111352521011608146

MojoGrimoire.Elab.wayOf_elabExpr 13995436271514301298
```
