import VersoManual
import MojoGrimoire.Core.TextView
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of views of a text" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.textSpan MojoGrimoire.Core.isTextSpan MojoGrimoire.Core.isHeldText MojoGrimoire.Core.staticName MojoGrimoire.Core.staticText MojoGrimoire.Core.staticField MojoGrimoire.Core.byteSpan MojoGrimoire.Core.codepointName MojoGrimoire.Core.codepointTy MojoGrimoire.Core.noneTypeName MojoGrimoire.Core.noneTy
*Definition: views of a text.* A `StringSpan` is a view of a text, or of a part of
it: it refers to the text and holds no copy. `StringSlice` is another name for it.
A `StaticString` is a view of a literal, which never dies, so it is a value that
refers to no variable. The view of the bytes of a text is a `Span[UInt8, _]`.
A `Codepoint` is the number that Unicode gives a character. `NoneType` is a type of the
library too, with one value.
:::

:::readable MojoGrimoire.Core.heldViewTy
*Definition: the view in a field.* A field `StringSpan[Self.o]` holds a view of a
text, and a field `Span[T, Self.o]` one of elements.
:::

:::readable MojoGrimoire.Core.plainViews
*Definition: a view with an open origin.* A type that leaves the origin of a view open
says no more than that it is a view, and whether the view may change its elements, where
the type says it.
:::

```pins
MojoGrimoire.Core.textSpan 829099476318690073

MojoGrimoire.Core.isTextSpan 2108620890302998873

MojoGrimoire.Core.staticName 11111753710947230214

MojoGrimoire.Core.staticText 5789413544331565879

MojoGrimoire.Core.staticField 4680251049652388342

MojoGrimoire.Core.byteSpan 2028856590466753834

MojoGrimoire.Core.codepointName 10761953752077334272

MojoGrimoire.Core.codepointTy 5517970770969953040

MojoGrimoire.Core.heldViewTy 16569168651830801882

MojoGrimoire.Core.plainViews 6670736307885214725

MojoGrimoire.Core.noneTypeName 6313979146609051805

MojoGrimoire.Core.noneTy 10343635745810651421

MojoGrimoire.Core.isHeldText 11336510234154047458
```
