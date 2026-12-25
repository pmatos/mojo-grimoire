import VersoManual
import MojoGrimoire.Check.Signature
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Signature`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Signatures: readable blocks" =>

:::moduleDocs
:::

Mojo resolves each free function's signature and each struct's
declaration by first occurrence of each name, and each method's with its
struct's members. A body that uses a function or a method makes Mojo
resolve its signature at that use.

:::readable MojoGrimoire.Check.resolveReached MojoGrimoire.Check.resolveArguments MojoGrimoire.Check.resolveConformances MojoGrimoire.Check.resolveParams MojoGrimoire.Check.resolveSignature
*Rule: a free function's signature resolves the structs it names.* First check
parameter order in all function types of the signature. The parameters then resolve
in their order, and then the result. A list or an array of a struct, under
any number of lists and arrays, resolves that struct's declaration at the
function's place, as a field does (`resolveStruct`). A `mut`, `var` or
`ref` parameter resolves it only through a list or an array of lists or
arrays: `mut x: List[Pair]` resolves nothing, and `mut x:
List[List[Pair]]` resolves `Pair`. A struct among the arguments of a type of
tuples, optional values or dictionaries is resolved too, unless the parameter
is `mut` or `ref`. A parameter of the struct's own type
resolves nothing of its declaration, and neither does a type in the body.
But every struct that a parameter's type or the result names, itself or
as its elements and under any convention, has its conformances checked
there (`checkConformances`). Each parameter is checked whole before the
next: its type, a type that no declaration names being the error at the
function, then the conformances of the structs it names, an unknown trait
being the error at the struct, then a `deinit` convention, which only a
method's receiver may have, then its struct, then a name repeated from an
earlier parameter, `duplicate`. So `def g(deinit x: Nope)` is the unknown
type, `def g(deinit x: S)` is `S`'s unknown trait, if it has one, and
`def g(x: Int, x: List[Pair])` is `Pair`'s cycle when
`@fieldwise_init struct Pair: var halves: Array[Pair, 2]` is rejected at
its declaration.
A result that is a view must name an origin, or it is `invalidType`. Last come
the function's decorators that Mojo knows (`decoratorErrors`).
:::

:::readable MojoGrimoire.Check.registerOrigins
*Rule: register-passable origins.* After all origin names resolve,
naming a register-passable `mut` or `var` parameter is
`escapingReference`. This includes a `read` parameter of a struct
declaring `RegisterPassable` (`registerOrigin`). The rule applies at a
use and at a declaration whose predecessors resolve cleanly. A parameter
with an origin of its own, `ref [o] a: T`, has a place whatever its type.
:::

:::readable MojoGrimoire.Check.partsPresent MojoGrimoire.Check.refPresent MojoGrimoire.Check.refsPresent
*Rule: the parts in an origin.* A part that an origin names must be there. In
`ref [a.x] T` the type of `a` has a field `x`, or the declaration is
`unknownAttribute`. In `ref [a[0]] T` or `ref [a[i]] T` it is a list, since an array has no
place for its elements alone. `ref [a[]] T` needs a pointer, and is
`noMatchingMethod` for a list. The origin before a parameter names only
parameters that come before it; any other name has the error that it has in the
origin of a result (`originNameError`). A
parameter that is passed by value there is `escapingReference`. These errors come after
that of the parameter's type, and before those of the next parameter.
:::

:::readable MojoGrimoire.Check.checkOrigin
*Rule: declared origins.* The origin of a function that returns a
reference names only parameters passed as `read`, `mut`, `ref` or
`var`. Another name that is declared, such as that of a function or of a type,
has no memory origin, $`\mathsf{escapingReference}`, and one that nothing
declares is $`\mathsf{unknownVariable}` (`originNameError`). A `read` parameter of a type used by value
(`byValueIn`), such as $`\mathsf{Int}` or a `TrivialRegisterPassable`
struct, is passed by value and has no memory origin, which is
$`\mathsf{escapingReference}`: where a body first uses the function,
always, and at its own place, when what Mojo resolves first resolves
cleanly (`resolvesBefore`). Mojo finds such a parameter as it resolves the origin's
names in order, until a name it does not know, once it has resolved the
types of the parameters and the result, and before the other
parameters' conventions. Where a reference result is allowed, its type may
be $`\mathsf{None}`, but the body has no location of that type to return.
The parameters that the origin of a returned pointer names are subject to the
same rule. An untracked origin names no parameter and is always allowed.
:::

:::readable MojoGrimoire.Check.originNames MojoGrimoire.Check.methodHead MojoGrimoire.Check.methodSignature (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: a method's signature.* A method's signature is resolved in this
order. First check parameter order in the function types of the entire
signature. For each parameter check the type, the `deinit` restriction
and the name, in that order. Then check the result and the names of its
origin, each a parameter, where a `read` parameter of a type
used by value is rejected when that check is asked for. Next come the
remaining register-passable origins, then the decorators that Mojo knows
(`decoratorErrors`), then the receiver, and finally an operator
method's operand count and any result requirement (`methodHead`). The other
decorators (`unknownDecorators`) have their turn after the body, or right here
for a method without one.
A second operand of `__mlir_i1__` gives `arityMismatch` before Mojo
checks the result. In `def other(a: Nope)`, the unknown type takes
precedence over any receiver error. Likewise, an origin
on a `read` $`\mathsf{Int}` comes before a missing receiver or a wrong
number of operands. The remaining origin conventions are checked
with the body, after the receiver. No struct has a method `__new__`: once the types of its
parameters are found, it is `invalidSelf`.
:::

:::readable MojoGrimoire.Check.resolvedFrom MojoGrimoire.Check.resolvedInOrder
*Definition: the structs resolved in declaration order.* Taking the
declarations in type order (`typeOrder`), each free function's signature and each
struct's declaration resolve the structs they reach, up to the first
declaration whose resolution fails, if one does. Those structs are resolved before a
body that uses one: a cycle closes where the resolution that met it
started, so of `struct B: var as_: Array[A, 1]` and a later `A` that
declares a destructor and goes on only through `Array[Array[B, 1], 1]`,
`B` resolves `A` and no cycle is rejected. The program alone fixes these
structs, so they are the same at every use.
:::

:::readable MojoGrimoire.Check.methodResolution_inOrder MojoGrimoire.Check.funResolution_inOrder
*Theorem: resolution from the structs resolved in declaration order.*
Resolving a method or a free function from the structs that the
declarations resolve in their order (`resolvedInOrder`) is resolving it
from the structs that the declarations resolve when they are taken in
their order from the first, with none resolved yet (`resolvedFrom`): the
two give the same result at every use.
:::

:::readable MojoGrimoire.Check.methodResolution MojoGrimoire.Check.funResolution MojoGrimoire.Check.calleeResolution MojoGrimoire.Check.subscriptCallee MojoGrimoire.Check.namedLookupOperators MojoGrimoire.Check.resolvedEarly MojoGrimoire.Check.resolveCallee MojoGrimoire.Check.lateResolution (pin := MojoGrimoire.Check.inferredOperatorArity) (pin := MojoGrimoire.Check.malformedRepeat)
*Rule: a signature resolved where a body first uses it.* A body that
calls a free function, or looks a method up, by name, by an operator or
by a subscript, resolves the callee's signature there: its error is the
call's, before the rest of the body. For a free function, it resolves
the signatures of all overloads in declaration order before typing the
arguments, including the signatures of overloads that cannot fit. Their
bodies wait for their own turn. A call by name, of a function or of
a method that no operator, subscript or value called through its
`__call__` looks up, resolves it before its arguments are typed. This
includes `T.__truediv__(t, zz)`, where the operand count of the
declaration is checked before `zz`, and the other methods of
`namedLookupOperators`. The other operators that inference
calls (`inferredOperatorArity`) have the later resolution below. A
subscript, and a call by name of a getter or a setter, resolve it once
the receiver is typed, as `xs[zz][0]` reports `zz`. An operator, a value
called through its `__call__`, and a call by name of their methods, type
the operands first, as `-zz + u` and `S.__add__(s, zz)` report `zz`. A free function is resolved as at its
own place, its name, its `out` parameters, its signature, with the
structs that a list or an array in it reaches, and its conventions, and
then the names of its origin, where a `read` parameter of a type
used by value is rejected. Then the remaining register-passable origins are
checked, and the other conventions are left to its body. A method's lookup resolves its struct's
declaration first, then the method's signature as at its declaration.
A second declaration with an invalid receiver, a missing input type,
a wrong operator count or an invalid operator result (`malformedRepeat`)
resolves next. No method of another name resolves at this lookup. A
struct that the declarations resolved in their order is not resolved
again. A struct's initializer is resolved with its struct, and a
variable that hides the callee's name resolves nothing.
:::

:::readable MojoGrimoire.Check.structMisfit
*Definition: the misfit of a method looked up.* The method $`m` of a
value of a struct type has the error that its resolution reports
(`methodResolution`), such as an operator method that takes another
number of operands, the receiver among them, than its operator. A value of any
other type has none.
:::

```pins
MojoGrimoire.Check.partsPresent 16418254659853514569

MojoGrimoire.Check.refsPresent 14948038369056087263

MojoGrimoire.Check.registerOrigins 12356715890839215817

MojoGrimoire.Check.resolveReached 3205681743779236478

MojoGrimoire.Check.resolveConformances 4925080503002273990

MojoGrimoire.Check.resolveParams 7858928629437743796

MojoGrimoire.Check.resolveSignature 15459399515103851896

MojoGrimoire.Check.checkOrigin 7792355319041804022

MojoGrimoire.Check.originNames 9412542553696051543

MojoGrimoire.Check.methodHead 5080761812444587483

MojoGrimoire.Check.methodSignature 11663167916004323138

MojoGrimoire.Check.operatorArity 4946874952744500260

MojoGrimoire.Check.operatorMisfit 13601727014169234870

MojoGrimoire.Check.methodResolution 6775674564069897138

MojoGrimoire.Check.funResolution 18229263040434537114

MojoGrimoire.Check.calleeResolution 6553936047178799157

MojoGrimoire.Check.resolvedEarly 18276516948261472475

MojoGrimoire.Check.resolveCallee 14883029663511309471

MojoGrimoire.Check.lateResolution 8492879482256260199

MojoGrimoire.Check.structMisfit 8485405786209112542

MojoGrimoire.Check.resolvedFrom 17493921905047500253

MojoGrimoire.Check.resolvedInOrder 1540137869547856007

MojoGrimoire.Check.subscriptCallee 5835345224169826306

MojoGrimoire.Check.methodResolution_inOrder 13151916040960571581

MojoGrimoire.Check.funResolution_inOrder 12149279117439117175

MojoGrimoire.Check.inferredOperatorArity 11698376067999675064

MojoGrimoire.Check.malformedRepeat 12918188295986796944

MojoGrimoire.Check.namedLookupOperators 12658123239459195130

MojoGrimoire.Check.resolveArguments 3312537484712263933

MojoGrimoire.Check.refPresent 1479624972516206722

```
