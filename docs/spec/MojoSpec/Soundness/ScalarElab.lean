import VersoManual
import MojoGrimoire.Soundness.ScalarElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction in scalar expressions" =>

:::moduleDocs (fingerprint := "17430593688840017887")
:::

:::readable MojoGrimoire.Soundness.opDrops_no_owned MojoGrimoire.Soundness.out_no_drops (fingerprint := "8133812202849461264")
When the context owns no slots, no operand contributes a drop, and an operation with no destruction to schedule keeps its syntax.
:::

:::readable MojoGrimoire.Soundness.split_no_owned (fingerprint := "16236112618434586308")
When the context owns no slots, an assignment has nothing to destroy before its store.
:::
