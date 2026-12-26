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
(`rejectSetterOnly`). An attribute of a struct that declares `__setattr__` but
not `__getattr__` is the same.

:::readable MojoGrimoire.Check.intElemIndices MojoGrimoire.Check.bareIntElemIndices
*Definition: the indices a store into an `Int` reads late.* A store into
the element of an $`\mathsf{Int}`, $`k[i]`, reads $`i` once the value is
evaluated, and so does a store into an element of an $`\mathsf{Int}`
that holds it, $`k[j][i]`, which reads $`j` too. A getter read late in
such an index is called then, after the value, and destroys what it last
uses only then: its index is checked where the place is, bare of those
destructions, and the getter's load is checked once the value is.
:::

:::readable MojoGrimoire.Check.valueSubscript
*Definition: a subscript read through its getter.* A subscript `q[i]` of
a struct that declares `__getitem__` but not `__setitem__` is what its
getter gives: the call `S.__getitem__(q, i)`. An attribute that `__getattr__`
answers without a `__setattr__` is read so too. When `q` has an error, that of an
index inside it comes before that of a member that is missing: `xs[zz].bad[0] = 9`
is the error of `zz`.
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
before the value assigned is checked. A reference that may be changed
is assigned through as the reference that a call returns, which inference
makes of it (*Destinations of writes*), so it does not reach this rule.
:::

:::readable MojoGrimoire.Check.setterLiteral
*Rule: assigning a literal through a setter.* In `q[i] = [...]`, the
literal initializes a value of the type that the getter of `q` gives. Its
elements are typed and converted to that type's elements one at a time, in
order, as in a declaration, where an origin that the type names is that of the receiver: with a getter that gives
$`\mathsf{List}[\mathsf{Int}]`, `q[i] = [True, nope]` is
$`\mathsf{typeMismatch}`, whatever `nope` is. An array literal of the wrong
length, or a literal where the getter gives a type that takes none, is
$`\mathsf{noMatchingInit}` once its elements are typed. The literal is then
built, which copies its elements. When its type does not fit the setter's
parameter, the assignment is $`\mathsf{immutablePlace}` if the setter
changes `q` and `q` may not change, and $`\mathsf{typeMismatch}`
otherwise. A literal of $`\mathsf{Int}`s of the wrong
length is left to the setter call, after its receiver.
:::

:::readable MojoGrimoire.Check.checkSetter MojoGrimoire.Check.storedValue MojoGrimoire.Check.recheckByRef
*Definition: checking a setter call.* Before it checks `q[i] = v` as the
call `S.__setitem__(q, i, v)`, Mojo types `q`, resolves the getter's
signature and then the setter's, either error coming first, then checks
the types of
the getter call `q[i]`, which is never made, so that it raises, its implicit copies, the
rejected cycles that copying its arguments or result finds and the errors
of a later pass do not count, though a cycle inside the receiver or an
index does, an element of a literal index, at any depth, among them, and then the type of `v` against the getter's
result, before an implicit conversion to what the setter takes, but for the origins that the two types name. A text
literal stored where the elements are views of a variable's text, as in `d[1] = "q"` after `var d = {1: s.strip()}`, is
`unprovenConstraint`, since nothing shows that the literal's text is one of `s`. A function index requiring a conversion available only to
a name is not reported here either: the
setter call reports it, after the errors of `v`. So `q[h] = nope` and
`q[[h]] = nope` report the unknown name, with such an `h`. The index's own
expression is still typed here, so a mismatch or an implicit copy in a call
inside the index, as in `q[pick(h)] = nope`, comes before the errors of
`v`, and so do the other errors of the index. A literal is checked
as `setterLiteral` says.
Validation's state is left as it was. The implicit conversion of a conditional
value is seen through (`storedValue`), also where something dies once the
conversion is done.
:::

```pins
MojoGrimoire.Check.valueSubscript 13401885447583948824

MojoGrimoire.Check.rejectSetterOnly 9081547250292243079

MojoGrimoire.Check.assignGetter 11050173636222575050

MojoGrimoire.Check.checkSetter 2952313970107437811

MojoGrimoire.Check.setterLiteral 8274946458311854711

MojoGrimoire.Check.recheckByRef 6848675009422489214

MojoGrimoire.Check.intElemIndices 9592633800077877368

MojoGrimoire.Check.bareIntElemIndices 4544435634507900243

MojoGrimoire.Check.storedValue 6901135041842379591
```
