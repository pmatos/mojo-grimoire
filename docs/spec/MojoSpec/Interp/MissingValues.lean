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

:::readable MojoGrimoire.Interp.AddressBook.numbered MojoGrimoire.Interp.fillEmpty MojoGrimoire.Interp.fillAround MojoGrimoire.Interp.partAt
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

:::readable MojoGrimoire.Interp.numberedEmpty
*Rule: a number -1 in what an `Optional` holds.* An `Optional` of a descriptor of a file, or of a tuple whose spare pattern is that of one, is empty
whenever that number is -1, also when a program gives it such a value. What the other elements of the tuple hold is then
lost: no copy of it is made, and its destructor does not run.

```
var o = Optional[Tuple[RawFileDescriptor, Int]]((RawFileDescriptor(unsafe_unchecked_value=-1), 7))
print(o.__bool__())    # False
```
:::

:::readable MojoGrimoire.Interp.AddressBook.flagless
*Definition: an `Optional` with no flag.* What it holds has a pattern of bytes that none of its values has, which stands
for the empty one. Any other `Optional` has a flag beside what it holds.
:::

```pins
MojoGrimoire.Interp.AddressBook.numbered 5912444560878619582

MojoGrimoire.Interp.numberedEmpty 54363479018182645

MojoGrimoire.Interp.AddressBook.flagless 507138381795696317

MojoGrimoire.Interp.unsetOf 6435664613047988374

MojoGrimoire.Interp.fillEmpty 14038825147004757750

MojoGrimoire.Interp.fillAround 17255750328106905015

MojoGrimoire.Interp.partAt 13960007528507228042
```
