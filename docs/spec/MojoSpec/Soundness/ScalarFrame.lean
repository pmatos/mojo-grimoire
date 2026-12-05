import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs (fingerprint := "12055773119491938148")
:::

Each owned scalar variable has its own root in the store. A frame relates those cells to the initialization facts for the variables in scope.

:::readable MojoGrimoire.Soundness.scalarBinding MojoGrimoire.Soundness.ScalarCell MojoGrimoire.Soundness.ScalarFrame (fingerprint := "484940389209107713")
Owned bindings occur in scope order and have distinct names and addresses. Each scalar cell holds a blank or a complete value. Definite initialization and definite emptiness each restrict its contents.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.lookup MojoGrimoire.Soundness.ScalarFrame.separate MojoGrimoire.Soundness.ScalarValue.valueAt MojoGrimoire.Soundness.ScalarFrame.agrees (fingerprint := "11161906127432910681")
A live scalar name denotes its own allocated root. A complete scalar value has its declared type, so an initialized root agrees with the static type and initialization facts of its binding.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.keep MojoGrimoire.Soundness.ScalarFrame.allocated MojoGrimoire.Soundness.ScalarFrame.extend MojoGrimoire.Soundness.ScalarFrame.push MojoGrimoire.Soundness.ScalarFrame.declare (fingerprint := "3398867694818632504")
A frame is preserved by store changes that leave its addresses untouched, and so by every extension of its store, such as a call leaves. Allocating at the end of the store preserves the existing cells and associates a fresh binding with the newly allocated cell.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.drop (fingerprint := "10866211729764419579")
When a nested scope ends, dropping the same number of leading variables and bindings preserves agreement for the outer scope.
:::
