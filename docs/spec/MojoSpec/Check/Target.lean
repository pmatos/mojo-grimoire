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

:::moduleDocs (fingerprint := "10709975670169621229")
:::

An assignment without `var` to a declaration, rather than to a variable,
is `immutablePlace` before its value. A declaration is a struct or a
function of the program, or a name of the standard library's prelude that
the program does not hide with a struct or a function of its own, when no
variable in scope has its name.

A subscript of a function, or of a prelude name, is `immutablePlace` too.
The place is read from its variable outward, each index expression is
checked in turn, and only then does the declaration's immutability come,
before an index that does not fit and before the value. A subscript of a
struct of the program, a field of a declaration and a transfer are left to
the rules that report their own error.

:::readable MojoGrimoire.Check.indexRoot MojoGrimoire.Check.checkIndexExprs MojoGrimoire.Check.declarationTarget MojoGrimoire.Check.rejectSubscriptTarget (fingerprint := "8172046108976383265")
*Definition: assignment targets.* The root of a place, where every step
from it is a subscript, is the name it starts from. Rejecting a target
that is a subscript of a prelude name first checks its index expressions
from the innermost out, each as a value of its own, and then reports that
the target may not change.
:::
