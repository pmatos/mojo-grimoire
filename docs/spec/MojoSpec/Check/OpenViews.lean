import VersoManual
import MojoGrimoire.Check.OpenViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views that the caller decides about" =>

:::moduleDocs
:::

In `def f(s: Span[Int, _])` nothing says whether the elements that `s` shows may
change, and in `def f(ref xs: List[Int])` nothing says it of `xs`. The caller
decides.

:::readable MojoGrimoire.Check.VarState.callerDecides
*Definition: a view that the caller decides about.* It is a view that a parameter
with no written mutability takes, in any convention, a view made of it, or a view
of a `ref` parameter. `Span[mut=True, T, _]`, `Span[mut=False, T, _]` and
`StringSpan` say what they are.
:::

:::readable MojoGrimoire.Check.mayShowChange MojoGrimoire.Check.PassedLoc.asView
*Rule: such a view counts as one that may change its elements.* The function may
not change them. Still, among the operands of one operation the view is an access
that may change them. So for `s: Span[Int, _]` neither `print(s[0], s)` nor
`f(s, s)` is valid, and both are for `s: Span[mut=False, Int, _]`. A parameter
that says `mut=True` does not take the view.
:::

```pins
MojoGrimoire.Check.VarState.callerDecides 10674551871484208514

MojoGrimoire.Check.mayShowChange 9327522413991241988

MojoGrimoire.Check.PassedLoc.asView 14294046692400726862
```
