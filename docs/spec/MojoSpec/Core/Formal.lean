import VersoManual
import MojoGrimoire.Core.Formal
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.Formal` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Parameters as a call sees them: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.ParamKind MojoGrimoire.Core.Formal
*Definition: a parameter as a call sees it.* It has a name, a kind and, if it
has one, a default value. A parameter before `/` is positional-only, one after
`*` is keyword-only, `*xs` takes any number of arguments, `**k` takes those given by
other names, and any other is
regular: an argument may be given for it either way.
:::

:::readable MojoGrimoire.Core.defaultText? MojoGrimoire.Core.textDefault? MojoGrimoire.Core.plainLiteral MojoGrimoire.Core.plainText MojoGrimoire.Core.Formal.encode MojoGrimoire.Core.typeFormal MojoGrimoire.Core.typeParamName? MojoGrimoire.Core.FnParams.formals
*Definition: the parameters of a function type.* A function type gives the name,
the kind and the default value of each of its parameters, as
`def(a: Int, /, b: Int, *, c: Int = 4) thin` does. One with no name is
positional-only. No parameter of such a type takes any number of arguments. A
default value in a type is an integer, a Boolean literal or a text, `c: String = "k"`, or else stands for the
one of the declaration.
:::

:::readable MojoGrimoire.Core.keywordsAgree MojoGrimoire.Core.Formal.takesMany
*Definition: names that agree.* The names of two parameters agree when they are
the same, or when neither of the two is keyword-only.
:::

:::readable MojoGrimoire.Core.keptMark MojoGrimoire.Core.keptDefault MojoGrimoire.Core.keptDefault?
*Rule: defaults of a function value.* A function type keeps the default values of the function that the
value was made from. A call that leaves an argument out computes its default value then.
:::

:::readable MojoGrimoire.Core.directMark
*Rule: owned arguments of a bound function.* In `def h[F: def(var S) -> None](g: F)`, the call `g(x^)` gives `x`
to the parameter without a move. A call of a function by its name moves it.
:::

```pins
MojoGrimoire.Core.ParamKind 10475347846025659353

MojoGrimoire.Core.Formal 903087797022989784

MojoGrimoire.Core.defaultText? 1141303230579511438

MojoGrimoire.Core.textDefault? 3141092643806380200

MojoGrimoire.Core.Formal.encode 7816527558377008788

MojoGrimoire.Core.typeFormal 10934990936837423434

MojoGrimoire.Core.typeParamName? 11565883164935382618

MojoGrimoire.Core.FnParams.formals 6002810260347583212

MojoGrimoire.Core.keywordsAgree 15022359314761536707

MojoGrimoire.Core.Formal.takesMany 7335429686300957188

MojoGrimoire.Core.keptMark 2531116044672597061

MojoGrimoire.Core.keptDefault 18371190146039289969

MojoGrimoire.Core.keptDefault? 939469263979336764

MojoGrimoire.Core.directMark 1015114639116326310

MojoGrimoire.Core.plainLiteral 6979346525029253815

MojoGrimoire.Core.plainText 14087179957714637132
```
