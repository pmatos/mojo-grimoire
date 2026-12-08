import VersoManual
import MojoGrimoire.Soundness.ListIndexElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction and elements of a list" =>

:::moduleDocs (fingerprint := "4315258009903424363")
:::

An element `p[i]` gets no destruction when its place and its index get none.

:::readable MojoGrimoire.Soundness.tempPlace_index (fingerprint := "16877862484109626273")
Naming the temporaries that references point into keeps an element of a place when it keeps the place and the index.
:::

:::readable MojoGrimoire.Soundness.elabPlace_index (fingerprint := "12411657453650056741")
In a function that owns nothing to destroy, placing the destructions keeps an element of a place, when it keeps the place and the index, which makes no temporary.
:::
