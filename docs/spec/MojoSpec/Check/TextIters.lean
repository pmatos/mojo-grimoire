import VersoManual
import MojoGrimoire.Check.TextIters
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Iterators over a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.IterStep MojoGrimoire.Check.IterStep.mark MojoGrimoire.Check.IterOp MojoGrimoire.Check.IterOp.method MojoGrimoire.Check.IterOp.ofMethod MojoGrimoire.Check.IterOp.pieces
*Definition: iterators as values.* `s.codepoints()` is a value that shows the part of `s`
that is still to come. A program can ask for its length, take the next part, look at it, or
walk what is left. The methods that give one are `codepoints`, `codepoint_slices`, `graphemes`
and `bytes`, and the two that go backwards.
:::

:::readable MojoGrimoire.Check.iterMark MojoGrimoire.Check.IterOp.ty MojoGrimoire.Check.textIter? MojoGrimoire.Check.isTextIter MojoGrimoire.Check.IterOp.typeName MojoGrimoire.Check.IterOp.part MojoGrimoire.Check.IterOp.partName
*Definition: their types.* `s.codepoints()` is a `CodepointsIter[origin_of(s)]`, whose parts are
`Codepoint` values, and `s.codepoint_slices()` a `CodepointSliceIter[origin_of(s)]`, whose parts
are views of `s`. Two iterators have the same type when the same method made them and they
show the same text.
:::

:::readable MojoGrimoire.Check.IterOp.member MojoGrimoire.Check.IterOp.unmodelled
*Table: the members of an iterator.* `len(it)` is the number of parts that are left.
`next(it)` gives the next part. `it.next()` gives it as an `Optional`, and `it.peek_next()` does
so and leaves `it` as it is. An iterator has no subscript, no `==` and no truth value.
:::

:::readable MojoGrimoire.Check.IterOp.raises MojoGrimoire.Check.IterOp.params
*Rule: taking a part.* `next(it)` raises `StopIteration` when no part is left, so a function
that cannot raise must not call it. The iterator has to be in a place, `immutablePlace`
otherwise. Taking a part leaves the text as it is, so other views of the text stay valid.
:::

```pins

MojoGrimoire.Check.IterStep 11675400520243603344

MojoGrimoire.Check.IterStep.mark 5389881598404387686

MojoGrimoire.Check.IterOp 11923124718054905027

MojoGrimoire.Check.IterOp.method 4161977064384807401

MojoGrimoire.Check.IterOp.ofMethod 1706254356874707088

MojoGrimoire.Check.IterOp.pieces 13782106631065513399

MojoGrimoire.Check.iterMark 2461484037654312416

MojoGrimoire.Check.IterOp.ty 8234985024760896414

MojoGrimoire.Check.textIter? 14909855242917027586

MojoGrimoire.Check.isTextIter 17119078275518493500

MojoGrimoire.Check.IterOp.typeName 6316794506058060957

MojoGrimoire.Check.IterOp.part 5309850772086714095

MojoGrimoire.Check.IterOp.partName 18277947377931476651

MojoGrimoire.Check.IterOp.member 12196995897107488831

MojoGrimoire.Check.IterOp.unmodelled 1793334835530045165

MojoGrimoire.Check.IterOp.raises 3194455243347547470

MojoGrimoire.Check.IterOp.params 7718094868229727870
```
