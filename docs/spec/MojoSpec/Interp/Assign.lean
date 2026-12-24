import VersoManual
import MojoGrimoire.Interp.Assign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignment targets" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.locatedDrops MojoGrimoire.Interp.mapTarget MojoGrimoire.Interp.locatedDrops_self
*Definition: the place an assigned value replaces.* The value of an
assignment may destroy the place it is assigned to before it builds the new
value there. Its indices were evaluated already, so those drops name the
places the evaluated indices give, not the expressions written for them
(`locatedDrops`): the index of `l[i] = f(7)` is evaluated once. Only the
value's own drops change; those of its operands keep their places.
:::

:::readable MojoGrimoire.Interp.fixIndices MojoGrimoire.Interp.assignTo
*Definition: the indices of an assigned place.* Assignment through a
`ref` binding requires the part of the referent that it writes, up to the
first subscript, to be live before evaluation of the new value begins;
another part of the referent may have died already. Memory of the
program's own is written whether or not it holds a value. This also applies
to a list's length when the list is reached through an alias. An initializer can
then replace that value in place.
Assignment into the element of an $`\mathsf{Int}` keeps the order of `__setitem__`'s
arguments: the $`\mathsf{Int}` is located and the calls in the index run
first, then the value is evaluated, and the setter reads its operands from
the right, the value before the index, each pass in turn (`loadFirst`). So
in `n[z[k]] = k` the getter of `z` changes $`k` before $`k` is read, and
in `n[z[k]] = r[k]` the getter of `r` runs first. A getter there that
returns a reference is called in its turn and read with the plain operands:
in `n[z[q.a]] = q[0]`, where the getter of `z` changes `q.a`, the value is
`q.a` as `z` left it. When that $`\mathsf{Int}` is itself an element of an
$`\mathsf{Int}`, as in `n[z[k]][0] = v`, it is read late into a temporary
once the value and the index are read: the getter of `z` runs after the
calls of the value, the temporary takes the value, and it is stored back
into `n` after the getter of `z` runs again, through as many such
temporaries as the place has elements of an $`\mathsf{Int}` (`storeElem`). A literal of one
$`\mathsf{Int}` assigned is built as it is evaluated. Into any other place, the indices are evaluated first,
outermost first, each replaced by its value, as Mojo does before
it evaluates the value. Once each index is evaluated, the element
it names is located, so that an index out of bounds stops the run where
Mojo's does, before any later index is evaluated. The element
is located again once the value is evaluated. A value that builds its result there destroys the old
element between the two, at the place the evaluated indices name
(`locatedDrops`). The evaluator passes its own functions for locating a
place, evaluating and reading an operand, evaluating the value, calling
a getter and storing the value (`assignTo`). The value initializes the place where it stands, so it
builds the literals among its elements in their turn.
:::

```pins
MojoGrimoire.Interp.locatedDrops 9070745375384939478

MojoGrimoire.Interp.mapTarget 4807235052358666665

MojoGrimoire.Interp.locatedDrops_self 495791246421750440

MojoGrimoire.Interp.fixIndices 9993183528283263295

MojoGrimoire.Interp.assignTo 6034441196308961903
```
