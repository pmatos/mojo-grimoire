import VersoManual
import MojoGrimoire.Interp.UnsetElements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Elements that hold no value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.resizeUnset
*Rule: elements without a value.* `List[T](unsafe_uninit_length=n)` is a list of `n`
elements that hold no value, with room for exactly `n`. `xs.resize(unsafe_uninit_length=n)`
destroys the elements from `n` on, or adds elements that hold no value. A list that has to
grow for them moves the elements it has, as `append` does. `len` counts such elements, and
the list moves with them.
:::

:::readable MojoGrimoire.Interp.unsetOf
*Definition: what they are.* An assignment to such an element, or to a part of it, gives it a
value. Each field of a struct and each element of an array can get its value on its own:

```
var xs = List[Int](unsafe_uninit_length=2)
for i in range(2):
    xs[i] = i
```
:::

:::readable MojoGrimoire.Interp.endUnset MojoGrimoire.Interp.unsetMethod
*Limit: uses before there is a value.* Reading such an element or calling a method of it is not defined.
In a copy of the list the element has no value either. Its end does nothing when its type needs no
destruction (`trivialType`), and is not defined for any other type. That includes the end of the
old value in an assignment, so an element of the type `String` gets its first value by a pointer.
:::

```pins
MojoGrimoire.Interp.unsetOf 6435664613047988374

MojoGrimoire.Interp.endUnset 10376452674312561980

MojoGrimoire.Interp.unsetMethod 6403597647317729494

MojoGrimoire.Interp.resizeUnset 7709821888396013050
```
