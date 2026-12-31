import VersoManual
import MojoGrimoire.Interp.MissingValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Memory without a value: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.unsetOf
*Definition: a place that holds no value.* An element of a list can be there and hold no value. An assignment to such an
element, or to a part of it, gives it a value. Each field of a struct and each element of an array can get its value on its own:

```
var xs = List[Int](unsafe_uninit_length=2)
for i in range(2):
    xs[i] = i
```
:::

:::readable MojoGrimoire.Interp.fillEmpty MojoGrimoire.Interp.fillAround MojoGrimoire.Interp.partAt
*Rule: the memory of an empty optional number.* An empty `Optional` of a descriptor of a file holds the number -1. A pointer
to its memory reads that number, and a write of another one gives the `Optional` a value:

```
var o = Optional[RawFileDescriptor]()
var p = Pointer(to=o).unsafe_bitcast[Int32]()
print(p[])                               # -1
p[] = 6
print(o.__bool__(), o.value()._value)    # True 6
```

An empty `Optional` that is written to memory of numbers puts the number -1 there.

In an empty `Optional` of a tuple, the number of the element that says so is -1, and the other elements hold no value.
:::

```pins
MojoGrimoire.Interp.unsetOf 6435664613047988374

MojoGrimoire.Interp.fillEmpty 11109183380382168848

MojoGrimoire.Interp.fillAround 17255750328106905015

MojoGrimoire.Interp.partAt 13960007528507228042
```
