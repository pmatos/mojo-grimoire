import VersoManual
import MojoGrimoire.Check.TypedAhead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a call types first" =>

:::moduleDocs
:::

A subscript of a struct is a call of its getter. Its index is typed before the
struct is read, and then again as the argument of the call.

:::readable MojoGrimoire.Check.typeFirst
*Rule: what a call types first.* Before a call reads its first argument,
a place, the receiver of an in-place method that inference made is typed,
its indices included. This includes the receiver of `s += e` on a String. A subscript of a struct, which inference makes a
call of its getter, has its index typed against the getter's parameter,
as any subscript's index is, so that an unknown name or a type that does
not fit in it comes before a use of a moved or uninitialized receiver. So does an implicit copy in the index, or of a place it passes to
a `var` parameter, which Mojo reports after the types but before
such a use. An index that is itself a call returning a reference, with
releases around it or not, is typed by reference there, so the value it
points to is not copied. Errors of a later pass do not count there, nor an index with no type there, such as a literal of
$`\mathsf{Int}`s of the wrong length, or of elements that do not fit, which the call reports later. Neither
does a view or a pointer whose type differs from that of the parameter only in its origins. When the getter takes another number of arguments,
that is the error of the call, once the index has none of its own. An index that
is a function's name converts to the parameter's type as a name does
(`nameConverts`). Where the subscript is read late (`lateCheck`), neither
the copy nor a function conversion available only to a name counts. Validation's state is left
as it was. In the type phase the call types its index itself, so the index is typed
first only where the receiver has an error. Inside a call whose index and receiver are typed already, nothing is typed first again.
:::

```pins
MojoGrimoire.Check.typeFirst 13705856746371327576
```
