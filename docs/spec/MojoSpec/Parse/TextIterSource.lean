import VersoManual
import MojoGrimoire.Parse.TextIterSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What each iterator over a text does" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.textIterKinds MojoGrimoire.Parse.textIterSources
*Definition: the iterators over a text.* `s.codepoints()` is a value that holds a view of the part
of `s` that is still to come. The methods that make one are `codepoints`, `codepoint_slices`, `graphemes`,
`bytes` and `grapheme_indices`, and the two that go backwards.
:::

:::readable MojoGrimoire.Parse.leftOver MojoGrimoire.Parse.textIterSource MojoGrimoire.Parse.optionalTextSource MojoGrimoire.Parse.peekedTextSource MojoGrimoire.Parse.peekedBackSource
*Rule: taking a part.* `it.__next__()` gives the next part and raises `StopIteration` after the last one.
`it.next()` gives the first part that is left as an `Optional`, which is empty when none is. `it.peek_next()` does so and leaves
`it` as it is. `it.next_back()` and `it.peek_back()` do the same with the last part. An iterator that
goes backwards, such as `s.graphemes_reversed()`, does so for `__next__`, and thus for `next(it)`, a loop and `nth`, but its
`next()` takes the first part too.
:::

:::readable MojoGrimoire.Parse.countedTextSource MojoGrimoire.Parse.textBytesSource MojoGrimoire.Parse.textIndicesSource
*Rule: bytes and positions.* `len(it)` is the number of parts that are left. `s.bytes()` gives
each byte as a `UInt8`, and `s.grapheme_indices()` a tuple of the number of the byte where a grapheme cluster starts and
the cluster. That iterator has no `len`.
:::

```pins

MojoGrimoire.Parse.textIterKinds 11241433727939032134

MojoGrimoire.Parse.textIterSources 10040183061804019849

MojoGrimoire.Parse.textIterSource 8899316365981028267

MojoGrimoire.Parse.peekedTextSource 13603523328870259277

MojoGrimoire.Parse.leftOver 9020997990826736800

MojoGrimoire.Parse.optionalTextSource 10164745010076282223

MojoGrimoire.Parse.peekedBackSource 16158158665983503154

MojoGrimoire.Parse.countedTextSource 6544986058883612800

MojoGrimoire.Parse.textBytesSource 2841204440229345840

MojoGrimoire.Parse.textIndicesSource 12177023098614359915
```
