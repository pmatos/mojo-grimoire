import VersoManual
import MojoGrimoire.Core.Philox
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Random numbers: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.Block MojoGrimoire.Core.Block.ofNat MojoGrimoire.Core.Block.word MojoGrimoire.Core.Block.round MojoGrimoire.Core.Block.rounds MojoGrimoire.Core.philox
*Definition: the block function.* A key of 64 bits and a counter of 128 bits give
a block of four words of 32 bits. A round multiplies two of the words by fixed
numbers and mixes the halves of the products with the other two words and with the
key. The usual number of rounds is ten.
:::

:::readable MojoGrimoire.Core.SharedRandom MojoGrimoire.Core.SharedRandom.next
*Rule: the shared generator.* The numbers of 64 bits that a program draws are the
blocks of the counters 0, 1, 2 and so on, two numbers to a block. The key is 0
until the program sets one. So a program that sets no key draws the same
numbers in every run.
:::

```pins
MojoGrimoire.Core.Block 13463116380911745932

MojoGrimoire.Core.Block.ofNat 2018268749802947096

MojoGrimoire.Core.Block.word 9228327687692334687

MojoGrimoire.Core.Block.round 2396810835707145088

MojoGrimoire.Core.Block.rounds 10137690076719058798

MojoGrimoire.Core.philox 9569477130170946652

MojoGrimoire.Core.SharedRandom 3875351185961979572

MojoGrimoire.Core.SharedRandom.next 14310137591491660142
```
