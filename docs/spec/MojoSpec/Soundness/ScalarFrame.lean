import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs (fingerprint := "12333206894728116073")
:::

:::readable MojoGrimoire.Soundness.scalarBinding MojoGrimoire.Soundness.ScalarCell MojoGrimoire.Soundness.ScalarFrame (fingerprint := "484940389209107713")
The environment lists owned root bindings in the same order as the checker lists its locals. Their names and addresses are distinct. A scalar cell holds a blank or a complete value. Definite initialization and definite emptiness each restrict what can be stored there.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.lookup MojoGrimoire.Soundness.ScalarFrame.separate MojoGrimoire.Soundness.ScalarValue.valueAt MojoGrimoire.Soundness.ScalarFrame.agrees (fingerprint := "11161906127432910681")
Looking up a live scalar local finds its own allocated root. A complete scalar value has its declared core type, so the scalar frame satisfies the general checker-to-store agreement at each live root.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.keep MojoGrimoire.Soundness.ScalarFrame.allocated MojoGrimoire.Soundness.ScalarFrame.push MojoGrimoire.Soundness.ScalarFrame.declare (fingerprint := "10524859774154568669")
A frame is preserved by store changes that leave its addresses untouched. Allocating at the end of the store preserves the existing cells and associates a fresh binding with the newly allocated cell.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.drop (fingerprint := "10866211729764419579")
When a nested scope ends, dropping the same number of leading variables and bindings preserves agreement for the outer scope.
:::
