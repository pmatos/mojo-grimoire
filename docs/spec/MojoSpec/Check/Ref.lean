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

:::moduleDocs (fingerprint := "12256677617143959448")
:::

:::readable MojoGrimoire.Check.refTarget (pin := MojoGrimoire.Check.structMisfit) (fingerprint := "8682664638302362002")
*Rule: what a reference names.* $`\mathsf{ref}~x = e` needs $`e` to be a
place, which must be initialized, or a call or a method call whose
signature returns a reference. A place gives a reference to itself, or
to the origins of the reference it goes through, and may be changed when
its variable may be: through $`p\,\hat{}` too, as the compiler allows. A
call gives its origins as a located operand, a temporary origin argument
left out (#80). A call of a name that a variable in scope hides
is checked as a call, which rejects it when the variable's type has no
`__call__` (#176). So is a call of an operator method of a struct of
the wrong number of operands (`structMisfit`), by name or made by
inference from an operator such as `1 + u` or `-u`, which is
`arityMismatch` before the missing origin (#231). So is a method call
whose receiver's type lacks the method, which reports
$`\mathsf{unknownAttribute}`, or $`\mathsf{missingMethod}` of `__call__`
for a call of a field (#196), before the missing origin, and a method
call with another number of arguments than its signature takes, such as
$`xs.\mathtt{copy}(1)`, which reports its arguments' errors and then the
misfit (#410). An `and`, `or` or
`not` is no call, so a `ref` binding of one whose operand's `__bool__`
has the wrong number of operands is still `notAReference`, where the pin
reports the count first (#231).
Any other expression, a struct's construction included, is rejected.
A place through the element of an $`\mathsf{Int}` has no memory origin,
and is $`\mathsf{escapingReference}`, in a binding or a return alike,
once the place is typed, and in a return once its type is compared with
the result type, before any later error (#127).
:::

:::readable MojoGrimoire.Check.refSubscripts (fingerprint := "2078394784438875983")
*Rule: references that a subscript changes.* A reference bound with
`ref` is subscripted as one that may change when it may be changed, as
the rule above finds, with each `ref` parameter taken as one that may
change, and each reference as one that may when it is subscripted so
(#282). The compiler does not know a `ref` parameter's mutability, so it
subscripts `ref e = v`, with `v` a `ref` parameter, as one that may
change, though nothing may be changed through `e`. A reference that a
call returns through a `read` parameter is subscripted as one that may
not.
:::

:::readable MojoGrimoire.Check.withinOrigin (fingerprint := "16684585582372494429")
*Rule: a returned reference.* A function that returns a reference returns
one within its origin: each origin of the returned location, with its
indices into arrays left out, is a parameter the origin names. The compiler
gives a field and an element of a list an origin of their own, so returning
one, or anything under one, is $`\mathsf{escapingReference}`; an element
of an array, at any depth, stays within the array's origin.
:::

:::readable MojoGrimoire.Check.checkOrigin (fingerprint := "14821878178045850117")
*Rule: declared origins.* A function that returns a reference has a result,
and its origin names only parameters passed as locations: `read`, `mut`
or `ref`. A `var` parameter dies with the call, so a reference into it
would outlive its value. A `read` parameter of type $`\mathsf{Int}` or
$`\mathsf{Bool}` is passed by value and has no memory origin, which is
$`\mathsf{escapingReference}` (#225), when what the compiler resolves first
resolves cleanly (`resolvesBefore`). Only reaching a read-by-value parameter
in the origin forces that resolution check. The compiler finds it as it resolves the origin's
names in order, until a name it does not know, once it has resolved the
types of the parameters and the result, and before a $`\mathsf{None}`
result and the other parameters' conventions.
:::
