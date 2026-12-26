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
by name, `__getitem_param__`, which takes a parameter, `__hash__`, which takes a hasher,
`write_to` and `write_repr_to`,
which take a writer, `__iter__` and `__reversed__`, which give an
iterator, `get_type_name`, which gives a string, and the private methods
and fields `_unchecked_get`, `_compare`, `_write_self_to`,
`_to_device_type`, `_byte_size_favors_field_copy`,
`_is_convertible_to_device_type`, `_is_implicitly_encodable_to`,
`_array`, `_cabi_element_type`, `_cabi_length` and `_DeviceElementType`. So are `uninitialized` and
`unsafe_assume_init`, which are about elements that have no value yet.
:::

```pins
MojoGrimoire.Check.arrayGetName 7133017571604870625

MojoGrimoire.Check.concatName 11247863585032050641

MojoGrimoire.Check.concatLength 6093581099215630374

MojoGrimoire.Check.arrayOutsideMembers 10909816840643455962
```
