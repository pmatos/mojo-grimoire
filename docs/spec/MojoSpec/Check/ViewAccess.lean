import VersoManual
import MojoGrimoire.Check.ViewAccess
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Views and the places they show" =>

:::moduleDocs
:::

A view follows the rules of a reference to an element of its list. It is
valid while such a reference is, and it keeps the list alive. In two things
it differs from a reference: every use of it counts as an access of what it
shows, and a variable that holds it can be assigned another view.

:::readable MojoGrimoire.Check.borrowedLoc MojoGrimoire.Check.checkViewAccess
*Definition: views among the operands of an operation.* An operand that is
a view that can change its elements is an access that changes them, also
when the operation only reads. When an operation has a view among its
operands, no operand may change what another one reads. So
`print(xs[0:1], xs[1:2])` is not valid for a list `xs` that may change.
:::

:::readable MojoGrimoire.Check.checkPointerAccess
*Rule: pointers among the operands of `print`.* Two operands that are pointers
to one place are `argumentExclusivity` when one of them can change it. So
`print(p, p)` is not valid for a pointer that can change its target.
:::

:::readable MojoGrimoire.Check.assignView
*Definition: the assignment of a view.* An assignment to a variable that
holds a view makes it show other elements, and writes no element. The new
view must have the same type, which includes the origin and whether it can
change its elements. The variable is valid afterwards, also when its old
elements are gone. A parameter that is a view can be assigned only when it
is `var` or `mut`.
:::

```pins
MojoGrimoire.Check.borrowedLoc 18251594611668108237

MojoGrimoire.Check.checkViewAccess 13807087615523267755

MojoGrimoire.Check.assignView 18273240534297422228

MojoGrimoire.Check.checkPointerAccess 9594659571266120164

```
