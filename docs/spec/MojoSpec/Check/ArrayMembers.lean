import VersoManual
import MojoGrimoire.Check.ArrayMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.ArrayMembers` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Names of the members of an array: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.concatName MojoGrimoire.Check.concatLength
*Definition: the length that `concat` takes.* The signature of
`a.concat(b)` depends on the size $`j` of the array $`b`, so the call is
named with it: `concat` itself when $`j = 0`, or when the size of $`b`
is not known, and otherwise `concat$`$`j`. The size that a name of
`concat` carries is read back from it.
:::

:::readable MojoGrimoire.Check.arrayGetName
*Definition: the name of an array's `unsafe_get`.* A call of an array's
`unsafe_get` takes the name `unsafe_get$array`: it gives a reference into
the array, where a call of a list's `unsafe_get` that stays a call gives
a copy of the element, and an array and a list are one value when the
program runs.
:::

:::readable MojoGrimoire.Check.arrayOutsideMembers
*Definition: members of an array outside the subset.* The members of an
array that are outside the subset are `__init__` and `__deinit__` called
by name, `deinit_with`, which takes a closure, `__getitem_param__` and
`repeat`, which take a parameter, `__hash__`, which takes a hasher,
`unsafe_ptr`, which gives a pointer, `write_to` and `write_repr_to`,
which take a writer, `__iter__` and `__reversed__`, which give an
iterator, `get_type_name`, which gives a string, and the private methods
and fields `_unchecked_get`, `_compare`, `_write_self_to`,
`_to_device_type`, `_byte_size_favors_field_copy`,
`_is_convertible_to_device_type`, `_is_implicitly_encodable_to`,
`_array`, `_cabi_element_type`, `_cabi_length` and `_DeviceElementType`.
:::

:::readable MojoGrimoire.Check.holdsNone
*Definition: elements that hold `None`.* An element type holds `None`
when it is `None`, or a list or an array whose elements hold `None`. Such
elements do not conform to `Equatable`, so an array of them has no
`__contains__` that this specification defines yet.
:::

```pins
MojoGrimoire.Check.arrayGetName 1576772583496932499

MojoGrimoire.Check.concatName 590241450320094880

MojoGrimoire.Check.concatLength 10494939149542379719

MojoGrimoire.Check.arrayOutsideMembers 3493581059514797183

MojoGrimoire.Check.holdsNone 11792482746022598127
```
