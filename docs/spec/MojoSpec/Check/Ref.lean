import VersoManual
import MojoGrimoire.Check.Ref
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Ref`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "References: readable blocks" =>

:::moduleDocs
:::

The checking of references: what a `ref` binding or a returned reference may
point into, and whether it may be changed.

A reference is bound with `ref x = e`, where `e` is a located operand
(`MojoGrimoire.Check.locOf`): a place, or a call of a function or method
that returns a reference, whose temporary origin arguments are left out. Its origins are the places it may point into: the
place itself, or the origins of the arguments, a method's receiver
included, passed to the parameters that the callee's origin names. A
reference may be changed only when every origin may be, and a use of it
needs every origin initialized, so a value cannot be moved away and then
used through a reference to it. Binding the reference to a place, or
returning it, is no use of the place: the place may be uninitialized or
moved away, and only a later use of the reference is rejected.

A function returns a reference within its own origin: each origin of the
returned reference is a parameter the origin names, or an element of an
array, at any depth, of one. Mojo gives a field and an element of a
list an origin of their own. A `read` parameter of type `Int` or `Bool` has
no memory origin, so an origin may not name one, which validation reports
when no other declaration's resolution may fail first.

:::readable MojoGrimoire.Check.locatePlace MojoGrimoire.Check.readOuterIndexBase MojoGrimoire.Check.refOfPlace MojoGrimoire.Check.noMemoryOrigin MojoGrimoire.Check.refTarget MojoGrimoire.Check.refCall MojoGrimoire.Check.refLocated MojoGrimoire.Check.refReturn (pin := MojoGrimoire.Check.structMisfit)
*Rule: what a reference names.* $`\mathsf{ref}~x = e` needs $`e` to be a
place, which it locates: a bare or field place is not read, while a
subscript reads the container it indexes; or a call or a method call whose
signature returns a reference. A place gives a reference to itself, or
to the origins of the reference it goes through, and may be changed when
its variable may be: through $`p\,\hat{}` too, as Mojo allows. A
call gives its origins as a located operand, a temporary origin argument
left out. A `return` names its reference through the same located
operand, but a call that locates none, since an origin argument is a
temporary or is read late, is $`\mathsf{escapingReference}` there
(`refReturn`), once the returned value's type has been compared with the
result's. A call of a name that a variable in scope hides
is checked as a call, which rejects it when the variable's type has no
`__call__`. So is a call of an operator method of a struct of
the wrong number of operands (`structMisfit`), by name or made by
inference from an operator such as $`1 + u` or $`-u`, which is
$`\mathsf{arityMismatch}` before the missing origin. So is a method call
whose receiver's type lacks the method, which reports
$`\mathsf{unknownAttribute}`, or $`\mathsf{missingMethod}` of `__call__`
for a call of a field, before the missing origin, and a method
call with another number of arguments than its signature takes, such as
$`xs.\mathtt{copy}(1)`, which reports its arguments' errors and then the
misfit. So is a call that two overloads fit equally well, which reports
its arguments' errors and then $`\mathsf{ambiguousCall}`. An `and`, `or` or
`not` is no call, so a `ref` binding of one whose operand's `__bool__`
has the wrong number of operands is still $`\mathsf{notAReference}`, where Mojo
reports the count first.
A call with destructions around it, at any depth, names what the call
names, and its destructions are checked with it; a place with
destructions around it names nothing.
Any other expression, a struct's construction included, is rejected.
A place through the element of an $`\mathsf{Int}` has no memory origin,
and is $`\mathsf{escapingReference}`, in a binding or a return alike,
once the place is typed, and in a return once its type is compared with
the result type, before any later error.
A binding needs a place with a memory origin, one that has storage of its
own. A place whose variable is a `read` parameter, or a method's `read
self`, of a type that Mojo uses by value has none: the value is a copy,
and so is each of its fields, at any depth. Such a binding is
$`\mathsf{escapingReference}` too, once the place is typed, after a
duplicated name. A `mut`, `ref` or `var` parameter, a local variable and
a `read` parameter of a type with storage keep their memory origin. A
returned reference to such a place is $`\mathsf{escapingReference}` by
the rule of a returned reference, or of a declared origin.
:::

:::readable MojoGrimoire.Check.refSubscripts
*Rule: references that a subscript changes.* A reference bound with
`ref` is subscripted as one that may change when it may be changed, as
the rule above finds, with each `ref` parameter taken as one that may
change, and each reference as one that may when it is subscripted so. Mojo does not know a `ref` parameter's mutability, so it
subscripts `ref e = v`, with `v` a `ref` parameter, as one that may
change, though nothing may be changed through `e`. A reference that a
call returns through a `read` parameter is subscripted as one that may
not.
:::

:::readable MojoGrimoire.Check.withinOrigin
*Rule: a returned reference.* A function that returns a reference returns
one within its origin: each origin of the returned location, with its
indices into arrays left out, is a parameter the origin names. Mojo
gives a field and an element of a list an origin of their own, so returning
one, or anything under one, is $`\mathsf{escapingReference}`; an element
of an array, at any depth, stays within the array's origin.
:::

:::readable MojoGrimoire.Check.checkOrigin
*Rule: declared origins.* A function that returns a reference has a result,
and its origin names only parameters passed as locations: `read`, `mut`
or `ref`. A `var` parameter dies with the call, so a reference into it
would outlive its value. A `read` parameter of a type used by value
(`byValueIn`), such as $`\mathsf{Int}` or a `TrivialRegisterPassable`
struct, is passed by value and has no memory origin, which is
$`\mathsf{escapingReference}`, when what Mojo resolves first
resolves cleanly (`resolvesBefore`). Only reaching a read-by-value parameter
in the origin forces that resolution check. Mojo finds it as it resolves the origin's
names in order, until a name it does not know, once it has resolved the
types of the parameters and the result, and before a $`\mathsf{None}`
result and the other parameters' conventions.
:::

```pins
MojoGrimoire.Check.locatePlace 8185432249138086994

MojoGrimoire.Check.readOuterIndexBase 1421313206474741548

MojoGrimoire.Check.refOfPlace 230962414609795833

MojoGrimoire.Check.noMemoryOrigin 14965463027077775464

MojoGrimoire.Check.refTarget 3619579956020525997

MojoGrimoire.Check.refCall 8802423433449168468

MojoGrimoire.Check.refLocated 3230477231793381985

MojoGrimoire.Check.refReturn 11325505356999429074

MojoGrimoire.Check.structMisfit 185020710447029872

MojoGrimoire.Check.refSubscripts 12600636633277814195

MojoGrimoire.Check.withinOrigin 16684585582372494429

MojoGrimoire.Check.checkOrigin 12797514180031292170
```
