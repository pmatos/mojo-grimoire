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

:::readable MojoGrimoire.Core.defaultText? MojoGrimoire.Core.textDefault? MojoGrimoire.Core.Formal.encode MojoGrimoire.Core.typeFormal MojoGrimoire.Core.typeParamName? MojoGrimoire.Core.FnParams.formals
*Definition: the parameters of a function type.* A function type gives the name,
the kind and the default value of each of its parameters, as
`def(a: Int, /, b: Int, *, c: Int = 4) thin` does. One with no name is
positional-only. No parameter of such a type takes any number of arguments. A
default value in a type is an integer or a Boolean literal.
:::

:::readable MojoGrimoire.Core.keywordsAgree MojoGrimoire.Core.Formal.takesMany
*Definition: names that agree.* The names of two parameters agree when they are
the same, or when neither of the two is keyword-only.
:::

```pins
MojoGrimoire.Core.ParamKind 10475347846025659353

MojoGrimoire.Core.Formal 903087797022989784

MojoGrimoire.Core.defaultText? 8546121063930009255

MojoGrimoire.Core.textDefault? 14689513841519576898

MojoGrimoire.Core.Formal.encode 7816527558377008788

MojoGrimoire.Core.typeFormal 1485999108639924695

MojoGrimoire.Core.typeParamName? 11565883164935382618

MojoGrimoire.Core.FnParams.formals 6002810260347583212

MojoGrimoire.Core.keywordsAgree 15022359314761536707

MojoGrimoire.Core.Formal.takesMany 7335429686300957188
```
