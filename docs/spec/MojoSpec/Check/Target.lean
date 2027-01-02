import VersoManual
import MojoGrimoire.Check.Target
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Target`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Assignment targets: readable blocks" =>

:::moduleDocs
:::

An assignment to a List method like `xs.index` gives `immutablePlace`.
An assignment without `var` to a declaration, rather than to a variable,
is `immutablePlace` before its value. `None` and
`__is_run_in_comptime_interpreter` are the exception: in their assignment
a name of the value that names nothing in scope comes first, so that
`None = zz` and `None = [None, zz]` are `unknownVariable`, unless it is an
augmented assignment, `None += zz`, which is `immutablePlace` at once. An
explicit `None = None + zz` reads as the augmented one. A declaration is a struct or a
function of the program, or a name of the standard library's prelude that
the program does not hide with a struct or a function of its own, when no
variable in scope has its name.

A subscript of a function, or of a prelude name, is `immutablePlace` too.
The place is read from its variable outward, each index expression is
checked in turn, and only then does the declaration's immutability come,
before an index that does not fit and before the value. A subscript of a
value of the prelude whose type has no subscript, such as `None[0] = 1` or
`MutAnyOrigin[0] = 1`, is `notAList` instead, before its index
expressions and its value. A subscript of a struct of the program, a field
of a declaration and a transfer are left to the rules that report their
own error.

:::readable MojoGrimoire.Check.namesMethod MojoGrimoire.Check.indexRoot MojoGrimoire.Check.checkIndexExprs MojoGrimoire.Check.declarationTarget MojoGrimoire.Check.rejectSubscriptTarget
*Definition: assignment targets.* The root of a place, where every step
from it is a subscript, is the name it starts from. Rejecting a target
that is a subscript of a prelude name reports a value whose type has no
subscript at once; otherwise it first checks its index expressions from
the innermost out, each as a value of its own, and then reports that the
target may not change. A subscript of a subscript of a function reports the
inner one, since a function takes no parameters in brackets there. A subscript of the name of a type is no target of this
kind: it gives the type parameters, by the rule of members of a type's name. A member
of a type of the library, or a subscript of one, has the error of `lackedTarget?`. A method of a struct of the program
is no place, so an assignment to a subscript of it, `s.m[0] = 1`, is `immutablePlace` after the errors of its index expressions.
:::

:::readable MojoGrimoire.Check.augmentsSelf MojoGrimoire.Check.checkAlone MojoGrimoire.Check.typeValueFirst MojoGrimoire.Check.rejectDeclaration
*Rule: rejecting a declaration as a target.* A value augments the
name $`x` when it is $`x` with an arithmetic or a bitwise operator and $`e'`, as an augmented
assignment reads. When a declaration $`x` is assigned the
value $`e`, where $`x` is a name of the prelude whose value comes first and
$`e` does not augment it, the errors of $`e` come first (`checkAlone`): those of
its types, and of the implicit copies inside it. A place alone is not copied, so
`None = c` is the error of `None` whatever the type of `c`. Then comes the error
that $`x` may not change.

:::

:::readable MojoGrimoire.Check.literalTarget
*Rule: a literal as a target.* `3 = e` is `immutablePlace` after the errors of $`e`, and `3 += e` before them. A `lambda` before
the `=` is such a target too.
:::

:::readable MojoGrimoire.Check.rejectDeclaration_fails
*Fact: rejecting a declaration fails.* Rejecting a declaration as a target
never succeeds.
:::

```pins
MojoGrimoire.Check.namesMethod 686676136674082356

MojoGrimoire.Check.indexRoot 10106090081869229765

MojoGrimoire.Check.checkIndexExprs 9075445163158507854

MojoGrimoire.Check.declarationTarget 8947021872086756143

MojoGrimoire.Check.rejectSubscriptTarget 11213197882610419926

MojoGrimoire.Check.augmentsSelf 7026846143061095372

MojoGrimoire.Check.typeValueFirst 17347954842423678520

MojoGrimoire.Check.rejectDeclaration 8643775487440674167

MojoGrimoire.Check.rejectDeclaration_fails 9971762176883140962

MojoGrimoire.Check.checkAlone 16388768655899631664

MojoGrimoire.Check.literalTarget 10140839437882085453
```
