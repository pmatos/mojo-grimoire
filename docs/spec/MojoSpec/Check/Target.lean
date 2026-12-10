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

An assignment without `var` to a declaration, rather than to a variable,
is `immutablePlace` before its value. `None` and
`__is_run_in_comptime_interpreter` are the exception: their assignment
types the value first, so that `None = zz` is `unknownVariable`, unless it
is an augmented assignment, `None += zz`, which is `immutablePlace` at
once. An explicit `None = None + zz` reads as the augmented one. A declaration is a struct or a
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

:::readable MojoGrimoire.Check.indexRoot MojoGrimoire.Check.checkIndexExprs MojoGrimoire.Check.declarationTarget MojoGrimoire.Check.rejectSubscriptTarget
*Definition: assignment targets.* The root of a place, where every step
from it is a subscript, is the name it starts from. Rejecting a target
that is a subscript of a prelude name reports a value whose type has no
subscript at once; otherwise it first checks its index expressions from
the innermost out, each as a value of its own, and then reports that the
target may not change.
:::

:::readable MojoGrimoire.Check.augmentsSelf MojoGrimoire.Check.typeValueFirst MojoGrimoire.Check.rejectDeclaration MojoGrimoire.Check.rejectDeclaration_fails
*Definition: rejecting a declaration as a target.* A value augments the
name $`x` when it is a binary operation whose left operand is $`x` itself,
as an augmented assignment reads. Rejecting a declaration $`x` assigned
the value $`e` first types $`e` in the type phase, leaving the state as it
was, when $`x` is a name of the prelude whose value comes first and $`e`
does not augment it; it then reports that $`x` may not change.

*Fact: rejecting a declaration fails.* Rejecting a declaration as a target
never succeeds.
:::

```pins
MojoGrimoire.Check.indexRoot 3063214161536359463

MojoGrimoire.Check.checkIndexExprs 10404265979296896951

MojoGrimoire.Check.declarationTarget 9786299789517558135

MojoGrimoire.Check.rejectSubscriptTarget 12875476237932256710

MojoGrimoire.Check.augmentsSelf 16751141339663086811

MojoGrimoire.Check.typeValueFirst 1537900034989264330

MojoGrimoire.Check.rejectDeclaration 13826158358927729432

MojoGrimoire.Check.rejectDeclaration_fails 9971762176883140962
```
