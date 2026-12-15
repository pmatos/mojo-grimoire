import VersoManual
import MojoGrimoire.Check.Subscript
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Subscript`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Assigning a subscript of a struct: readable blocks" =>

:::moduleDocs
:::

The assignment of a subscript of a struct. Inference makes
`q[i] = v` a call of the struct's `__setitem__` when it declares one,
which validation checks as any call, after what Mojo checks
first (`checkSetter`). A subscript of a struct that declares
`__getitem__` but not `__setitem__` is what the getter gives, and is
assigned only through a reference that may be changed through
(`valueSubscript`, `assignGetter`). A subscript of a struct that declares
`__setitem__` but not `__getitem__`, read or in a place assigned to, is
`missingMethod` of its getter, which Mojo reports once it has
typed the subscript's receiver, before its index and the value
(`rejectSetterOnly`).

:::readable MojoGrimoire.Check.valueSubscript
*Definition: a subscript read through its getter.* A subscript `q[i]` of
a struct that declares `__getitem__` but not `__setitem__` is what its
getter gives: the call `S.__getitem__(q, i)`.
:::

:::readable MojoGrimoire.Check.rejectSetterOnly
*Rule: a subscript with no getter.* A place, read or assigned to, that
holds a subscript `q[i]` of a struct with a setter and no getter is
$`\mathsf{missingMethod}` of `__getitem__`. Mojo reports it
once it has typed `q`, from its variable outward, so the errors of `q`
itself come first, but before `i`, the value assigned, and the errors of
a later pass, such as a read of a moved or uninitialized receiver, or a
literal of $`\mathsf{Int}`s of the wrong length. Of several such
subscripts, the one nearest the place's variable is reported. A place that
cannot be typed, such as one read through a getter, is left to the
checking that reports its error.
:::

:::readable MojoGrimoire.Check.assignGetter
*Rule: assigning a subscript with no setter.* Mojo first types
the getter call `q[i]`, by reference: its type errors and its implicit
copies come first, but not the errors of a later pass, such as a read of
a moved receiver. When the getter returns a value, or a reference that may
not be changed through, such as one of a `self` that is `read`, the
assignment is $`\mathsf{immutablePlace}`, before those later errors and
before the value assigned is checked. Through a reference that may be changed, the
value is checked against the type it points to; the assignment itself,
which writes through that reference, is not yet modelled and is
$`\mathsf{notAList}`, as for the other subscripts of a struct used as
places.
:::

:::readable MojoGrimoire.Check.typeEagerIndex
*Definition: the parts of an index that convert at once.* A call in the
index of `q[i] = v` converts its arguments at once, before `v` is typed. So
in `q[pick(h)] = v`, a mismatch between `h` and the parameter of `pick`
comes before any error of `v`. The elements of a literal, and the index of
a subscript of a struct that declares `__setitem__`, convert only when the
call that takes them is made. So the mismatch of `h` in `q[[h]] = v` and
`q[r[h]] = v` comes after the errors of `v`, but one inside a call there,
as in `q[[pick(h)]] = v`, still comes before them.
:::

:::readable MojoGrimoire.Check.checkSetter MojoGrimoire.Check.recheckByRef
*Definition: checking a setter call.* Before it checks `q[i] = v` as the
call `S.__setitem__(q, i, v)`, Mojo types `q`, resolves the getter's
signature and then the setter's, either error coming first, then checks
the types of
the getter call `q[i]`, which is never made, so its implicit copies, the
rejected cycles that copying its arguments or result finds and the errors
of a later pass do not count, though a cycle inside the receiver or an
index does, an element of a literal index, at any depth, among them, and then the type of `v` against the getter's
result. An index whose function type differs from the getter's parameter
only in the names of nested function types is not reported here either: the
setter call reports it, after the errors of `v`. The mismatch is reported
here when it lies in a part of the index that converts at once
(`typeEagerIndex`). A literal of $`\mathsf{Int}`s of the wrong length is left to the
setter call, after its receiver, and a literal with no type expected,
also with releases around it, is not checked against the getter's result.
Validation's state is left as it was.
:::

```pins
MojoGrimoire.Check.valueSubscript 4882674865818796161

MojoGrimoire.Check.rejectSetterOnly 11394046700030016618

MojoGrimoire.Check.assignGetter 7158575314162077006

MojoGrimoire.Check.typeEagerIndex 666352232500141186

MojoGrimoire.Check.checkSetter 742063014305689280

MojoGrimoire.Check.recheckByRef 18002806951763316774
```
