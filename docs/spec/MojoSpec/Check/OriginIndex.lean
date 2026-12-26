import VersoManual
import MojoGrimoire.Check.OriginIndex
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The index in an origin" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.indexError MojoGrimoire.Core.IndexExpr.values MojoGrimoire.Core.IndexExpr.values.first MojoGrimoire.Core.IndexExpr.values.counted MojoGrimoire.Check.oneNumber MojoGrimoire.Check.indexKeyword MojoGrimoire.Check.sliceTy
*Rule: the type of an index.* The origin of `xs[i + 1]` is that of every element of `xs`, whichever number the index
gives. The index never runs, so `origin_of(d["none"])` is valid for a dictionary without that key, and
`origin_of(xs[f()])` for an `f` that may raise. But an index is checked as any other expression is, with the variables in
scope where the origin stands:

- A name that nothing in scope has is `unknownVariable`, a missing field or method `unknownAttribute`.
- Where a number is expected, a value of any type of number fits, and so does a list of numbers. Any other value, the
  name of a type or of a function, and a tuple are `noMatchingMethod`.
- Where a dictionary or a struct expects a value of one type, another is `typeMismatch`.
- The subscript of a list may name its only argument, `xs[idx=0]`.
- A slice of a list has no origin: `origin_of(xs[0:1])` is `escapingReference`. Among several arguments it is a value of
  the type `Slice`. A slice inside the index, `xs[ys[0:1][0]]`, is a
  value like any other.
- A parameter `ref xs` may not be changed there, so `xs.pop()` has no method that fits.
:::

:::readable MojoGrimoire.Check.elementType MojoGrimoire.Check.getterForm
*Rule: a subscript in an index.* An element of a list, an array or a view needs a number, and that of a struct what its
method `__getitem__` takes.
:::

:::readable MojoGrimoire.Check.tupleNumber MojoGrimoire.Core.IndexExpr.constant? MojoGrimoire.Core.IndexExpr.constant?.holds MojoGrimoire.Core.IndexExpr.mayRaise
*Rule: the subscript of a tuple in an origin.* It needs one number that is known before the program runs. Operators,
conditions and `Int` give one when they are applied to literals, so `origin_of(t[2 - 1])` is `origin_of(t[1])`. One that
reads a variable is `valueAsType`, and a call that may raise is `raisingCall`. What any other function gives, as in
`t[min(1, 2)]`, is the number of no element that a pointer has, and with a truth value or a slice it is `typeMismatch`.
:::

:::readable MojoGrimoire.Check.namesPart MojoGrimoire.Check.textError
*Rule: the subscript of a text in an index.* `s[byte=1]` and `s[codepoint=1]` are views of a part of `s`, and so are
those with a slice. A number without a name is `ambiguousStringIndex`, a slice without one `ambiguousStringSlice`, and
anything else `noMatchingMethod`.
:::

:::readable MojoGrimoire.Check.callType MojoGrimoire.Check.libraryType
*Rule: functions and constructions in an index.* When a function has several declarations and none fits, the error is
`noMatchingInit`. A construction that does not fit is always `noMatchingInit`. `len`, `Int`, `Bool` and `String` take a
struct only when it has the trait `Sized`, `Intable`, `Boolable` or `Writable`. The method alone is not enough.
:::

:::readable MojoGrimoire.Check.operatorType MojoGrimoire.Check.signedType MojoGrimoire.Check.indexOperators MojoGrimoire.Check.untested
*Rule: operators in an index.* An operator is a method of its left operand, or, for a number on the left that has none for
the right operand, the reflected method of the right one. A type without the method is `missingMethod`. A literal number on
the left that finds no reflected method is `noMatchingMethod`, and a number of a known type `typeMismatch`.
:::

```pins
MojoGrimoire.Check.indexError 10355384712588398151

MojoGrimoire.Core.IndexExpr.values 3418797136183509960

MojoGrimoire.Check.elementType 12610435300508767599

MojoGrimoire.Check.callType 1845519660434430096

MojoGrimoire.Check.libraryType 12075964753100064619

MojoGrimoire.Check.operatorType 14469632823957606035

MojoGrimoire.Check.signedType 5427329571814685469

MojoGrimoire.Check.indexOperators 13739006041865793187

MojoGrimoire.Check.untested 10910589336652484587

MojoGrimoire.Core.IndexExpr.values.first 11199085123091262762

MojoGrimoire.Core.IndexExpr.values.counted 17813962326965955516

MojoGrimoire.Check.oneNumber 4644064025957994128

MojoGrimoire.Check.indexKeyword 16780209975907619052

MojoGrimoire.Check.sliceTy 17635798450159440459

MojoGrimoire.Check.getterForm 3617290000135667542

MojoGrimoire.Check.tupleNumber 17395637987971721019

MojoGrimoire.Core.IndexExpr.constant? 12969435582616314363

MojoGrimoire.Core.IndexExpr.constant?.holds 14110707601997466131

MojoGrimoire.Core.IndexExpr.mayRaise 10035195476332167983

MojoGrimoire.Check.namesPart 16236009803848613594

MojoGrimoire.Check.textError 16162150112487022609
```
