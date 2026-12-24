import VersoManual
import MojoGrimoire.Check.TextViewOps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operations that give a view of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TextUnit MojoGrimoire.Check.TextUnit.name MojoGrimoire.Check.TextUnit.ofName
*Definition: units.* A subscript of a text names its unit: `s[byte=i]`,
`s[codepoint=i]` or `s[grapheme=i]`.
:::

:::readable MojoGrimoire.Check.TextBound MojoGrimoire.Check.TextBound.mark MojoGrimoire.Check.TextBound.ofMark MojoGrimoire.Check.TextBound.param
*Rule: bounds of a slice.* A bound is an `Int`, `None` or an `Optional[Int]`, or is
left out. An `Int` is not made from another type, not even another integer
type, so a `UInt` as a bound has no matching getter.
:::

:::readable MojoGrimoire.Check.ViewOp MojoGrimoire.Check.wholeText MojoGrimoire.Check.decodeKeywords MojoGrimoire.Check.shownBytes MojoGrimoire.Check.stripChars MojoGrimoire.Check.textItemMethod MojoGrimoire.Check.textSliceMethod MojoGrimoire.Check.ViewOp.ofMethod
*Definition: operations that give a view.* `strip`, `lstrip` and `rstrip` take away
whitespace, or the characters of an argument. `removeprefix` and `removesuffix` take
away an affix. A subscript gives one part, a slice the part between two positions, and
`as_bytes` a view of the bytes. `StringSpan(unsafe_from_utf8=b)` and `StringSpan(from_utf8=b)` go the
other way and view bytes as a text. A text where a view is expected becomes a view of all
of it.
:::

:::readable MojoGrimoire.Check.ViewOp.params MojoGrimoire.Check.ViewOp.result MojoGrimoire.Check.ViewOp.overloaded
*Rule: their types.* Each gives a view whose origin is the content of the text. The
arguments that name characters or an affix are texts of any kind. The strips and the
getters have several forms, so an argument that fits none of them is
`noMatchingMethod`.
:::

:::readable MojoGrimoire.Check.viewedCallee MojoGrimoire.Check.viewedArgs
*Notation: operands that are views.* The operations of a `String` that only read it take a
view in the place of the text and of each text among their arguments. The name of the
operation records which operands are views.
:::

```pins

MojoGrimoire.Check.TextUnit 8261798915775141599

MojoGrimoire.Check.TextUnit.name 9789126565502752292

MojoGrimoire.Check.TextUnit.ofName 15066314395281025029

MojoGrimoire.Check.TextBound 11405969889377082801

MojoGrimoire.Check.TextBound.mark 15096264792857428701

MojoGrimoire.Check.TextBound.ofMark 12985556342161218367

MojoGrimoire.Check.TextBound.param 12534628519691934858

MojoGrimoire.Check.ViewOp 18019744424050354903

MojoGrimoire.Check.wholeText 1766168876589120296

MojoGrimoire.Check.stripChars 9247146561761367456

MojoGrimoire.Check.textItemMethod 16228411505409390656

MojoGrimoire.Check.textSliceMethod 8342584548624018776

MojoGrimoire.Check.ViewOp.ofMethod 12947019344509249417

MojoGrimoire.Check.ViewOp.params 1994365589602956542

MojoGrimoire.Check.ViewOp.result 624035808372038892

MojoGrimoire.Check.ViewOp.overloaded 15849196460923433118

MojoGrimoire.Check.viewedCallee 4959492965843365018

MojoGrimoire.Check.viewedArgs 7586628865338475446

MojoGrimoire.Check.shownBytes 643242838769564637

MojoGrimoire.Check.decodeKeywords 17451478269364885852
```
