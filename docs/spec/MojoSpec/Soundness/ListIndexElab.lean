import VersoManual
import MojoGrimoire.Soundness.ListIndexElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Destruction and elements of a list" =>

:::moduleDocs (fingerprint := "17449480914587776400")
:::

An element `xs[i]` gets no destruction when its index gets none.

:::readable MojoGrimoire.Soundness.tempPlace_elem (fingerprint := "871216220038443969")
Naming the temporaries that references point into keeps an element of a variable when it keeps its index.
:::

:::readable MojoGrimoire.Soundness.elabPlace_elem (fingerprint := "17374291908782314794")
In a function that owns nothing to destroy, placing the destructions keeps an element of a variable, when it keeps the index, which makes no temporary.
:::
