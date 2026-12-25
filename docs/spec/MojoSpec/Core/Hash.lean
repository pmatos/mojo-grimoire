import VersoManual
import MojoGrimoire.Core.Hash
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The hash of a value" =>

:::moduleDocs
:::

$`\mathtt{hash}(v)` is a number of 64 bits. The hash of a key of a
dictionary or a set names the slot from which the key is looked for. So the
hash is part of what a program shows, through the order in which the keys
are copied and destroyed. A struct says in its `__hash__` which parts of it
a hasher takes. All sums and products in this section are
modulo $`2^{64}`.

:::readable MojoGrimoire.Core.foldedProduct MojoGrimoire.Core.rotatedLeft
*Definition: folding and rotating.* $`\mathit{fold}(a, b)` is the exclusive
or $`\mathit{lo} \oplus \mathit{hi}` of the lower and the upper 64 bits of
the exact product of $`a` and $`b`. $`\mathit{rotl}(x, n)` rotates the bits
of $`x` to the left by $`n` modulo 64 places.
:::

:::readable MojoGrimoire.Core.Hasher.startWord MojoGrimoire.Core.Hasher.pad MojoGrimoire.Core.Hasher.firstPad MojoGrimoire.Core.Hasher.secondPad MojoGrimoire.Core.Hasher.multiplier
*Definition: the constants.*

- $`P_0 = \mathtt{0x243f6a8885a308d3}`
- $`P_1 = \mathtt{0x13198a2e03707344}`
- $`P_2 = \mathtt{0xa4093822299f31d0}`
- $`P_3 = \mathtt{0x082efa98ec4e6c89}`
- $`M = 6364136223846793005`
:::

:::readable MojoGrimoire.Core.Hasher MojoGrimoire.Core.Hasher.word MojoGrimoire.Core.Hasher.twoWords MojoGrimoire.Core.Hasher.finish
*Definition: a hasher.* A hasher holds one word $`b`, which starts as
$`P_0`. It takes the parts of a value in turn, and gives the hash after the
last one.

- To take a word $`x`: $`b := \mathit{fold}(b \oplus x, M)`.
- To take two words $`x` and $`y` at once:
  $`b := \mathit{rotl}((b + P_1) \oplus \mathit{fold}(x \oplus P_2, y \oplus P_3), 23)`.
- The hash is $`\mathit{rotl}(\mathit{fold}(b, P_1), b)`.
:::

:::readable MojoGrimoire.Core.Hasher.scalar MojoGrimoire.Core.Hasher.encoding MojoGrimoire.Core.Hasher.number MojoGrimoire.Core.Hasher.bool
*Numbers and truth values.* A number gives the bits of its encoding, with
zeros above them and no copy of its sign. So `Int8(-1)` and `UInt8(255)`
have one hash, and `Int(-1)` has another.

- A number of at most 64 bits is one word.
- One of 128 bits is two words taken at once, the low one first.
- One of 256 bits is its low half, taken as 128 bits are, then its high
  half.
- `False` is the word 0 and `True` the word 1.
- `-0.0` equals `0.0` and has its hash, that of the word 0. A literal is the
  number that it becomes where nothing gives it a type.
:::

:::readable MojoGrimoire.Core.Hasher.lanes
*Vectors.* The lanes of a vector are taken two at a time, from the lane 0 on.

- Two lanes of at most 64 bits are two words taken at once.
- Of wider lanes, each is taken as a number of its type is.
:::

:::readable MojoGrimoire.Core.Hasher.bytesAt MojoGrimoire.Core.Hasher.bytes MojoGrimoire.Core.Hasher.text
*Strings and bytes.* A string is taken as its bytes in UTF-8. Of $`n` bytes, a
hasher first sets
$`b := (b + n) \cdot M`. Then it gives words, two at once, each read from
the bytes with the first one lowest:

- $`n > 16`: the last 16 bytes, then each block of 16 bytes from the start
  that ends before the last byte.
- $`8 < n \le 16`: the first 8 bytes and the last 8.
- $`4 \le n \le 8`: the first 4 bytes and the last 4.
- $`2 \le n \le 3`: the first 2 bytes and the last one.
- $`n = 1`: the byte, twice.
- $`n = 0`: two zeros.

The two parts overlap where there are fewer bytes than both together have.
:::

:::readable MojoGrimoire.Core.Hasher.ofKeyword
*Names of arguments.* A `StringDict` finds its keys by another hash, FNV-1a: it starts at
14695981039346656037, and for each byte of UTF-8 takes the exclusive or with it and then
multiplies by 1099511628211.
:::

:::readable MojoGrimoire.Core.Hasher.elements
*Sets.* A set gives one word, the exclusive or of the hashes of its
elements, each made by a hasher of its own. So the order of the elements
does not matter. An empty set gives the word 0.
:::

```pins
MojoGrimoire.Core.foldedProduct 7874138447592382636

MojoGrimoire.Core.rotatedLeft 18158015137778241840

MojoGrimoire.Core.Hasher.startWord 3024315272097691159

MojoGrimoire.Core.Hasher.pad 6304518638878809670

MojoGrimoire.Core.Hasher.firstPad 3446343587416227337

MojoGrimoire.Core.Hasher.secondPad 16294994824144187588

MojoGrimoire.Core.Hasher.multiplier 10645103483797964697

MojoGrimoire.Core.Hasher 5404131141303361722

MojoGrimoire.Core.Hasher.word 4980371331499330108

MojoGrimoire.Core.Hasher.twoWords 8248324704470848388

MojoGrimoire.Core.Hasher.finish 14973315318109515206

MojoGrimoire.Core.Hasher.scalar 16813865646576611876

MojoGrimoire.Core.Hasher.number 15686305945261653935

MojoGrimoire.Core.Hasher.bool 5297900111369903195

MojoGrimoire.Core.Hasher.bytesAt 14339661764892684132

MojoGrimoire.Core.Hasher.text 12188056516194011191

MojoGrimoire.Core.Hasher.elements 17687437127020029001

MojoGrimoire.Core.Hasher.bytes 241648920964905600

MojoGrimoire.Core.Hasher.ofKeyword 17824334752328297060

MojoGrimoire.Core.Hasher.encoding 7716792674128912819

MojoGrimoire.Core.Hasher.lanes 5352204450744633449
```
