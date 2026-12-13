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

:::readable MojoGrimoire.Check.rejectedDependency MojoGrimoire.Check.resolveStruct
*Rule: struct declarations.* A struct's declaration is resolved at its
place in the source, or earlier, when a struct resolved before it, or a
free function's signature before it, reaches it. Its conformances are
checked first (`checkConformances`): a name that is no trait of the
prelude is `unknownVariable`. Once its fields have distinct names and no
method has a field's name (`checkFieldNames`), a
`TrivialRegisterPassable` struct with a destructor breaks its trait,
`traitConformance` (`checkTrivialDestructor`). Then the rest of its
declaration is checked (`checkFieldDecls`): its destructor, each of its
initializers in the order they are declared, and then its field types.
Each initializer parameter resolves the struct it reaches at this point,
before any later parameter or field type. An ordinary method's parameters
do not resolve struct declarations here.
Then, field by field, a field that is a
list or an array of a struct, at any depth, resolves that struct now if
it is not resolved yet. A struct that declares no destructor,
`__deinit__` or its older name `__del__`, gets one synthesized,
which needs each such field's type to be `Deinitable`. A field whose
struct is still being resolved is rejected there, `recursiveStruct`
(`rejectedDependency`). This includes a field that leads back to a
struct through an initializer parameter alone. For example, when
`S.__init__` takes a `List[Pair]`, a field of `Pair` of type `Array[S, 2]`
needs `S` before its declaration is complete. There is one exception.
If the field closes cycles of fields and all of them pass through a
list, the field is accepted, as Appendix A explains. A struct that declares either
goes on only through a field of lists or arrays of lists or
arrays, and is never rejected so. A field of a struct type leads nowhere.
After these fields resolve the structs they reach, an explicit
initializer that repeats the one a `@fieldwise_init` struct synthesizes
is `duplicate` (`repeatedFieldwise`). A cycle of arrays therefore comes
before the repeat. A `TrivialRegisterPassable` struct with a field that
is not register-passable (`trivialMisfit`) gets no synthesized
initializer and breaks its trait, `traitConformance`. Lastly, a struct whose values a trait makes copyable, explicitly or
implicitly, has the method `copy`, so a field named `copy` redefines it,
`duplicate` (`checkCopyField`); Mojo reports it here too, at the end of
the declaration, before the struct's other methods and every body.
:::

:::readable MojoGrimoire.Check.resolveReached MojoGrimoire.Check.resolveConformances MojoGrimoire.Check.resolveParams MojoGrimoire.Check.resolveSignature
*Rule: a free function's signature resolves the structs it names.* The parameters resolve
in their order, and then the result. A list or an array of a struct, under
any number of lists and arrays, resolves that struct's declaration at the
function's place, as a field does (`resolveStruct`). A `mut`, `var` or
`ref` parameter resolves it only through a list or an array of lists or
arrays: `mut x: List[Pair]` resolves nothing, and `mut x:
List[List[Pair]]` resolves `Pair`. A parameter of the struct's own type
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
`def g(x: Int, x: List[Pair])` is `Pair`'s cycle.
:::

:::readable MojoGrimoire.Check.registerOrigins
*Rule: register-passable origins.* After all origin names resolve,
naming a register-passable `mut` or `var` parameter is
`escapingReference`. This includes a `read` parameter of a struct
declaring `RegisterPassable` (`registerOrigin`). The rule applies at a
use and at a declaration whose predecessors resolve cleanly.
:::

:::readable MojoGrimoire.Check.checkOrigin
*Rule: declared origins.* The origin of a function that returns a
reference names only parameters passed as `read`, `mut`, `ref` or
`var`. A `read` parameter of a type used by value
(`byValueIn`), such as $`\mathsf{Int}` or a `TrivialRegisterPassable`
struct, is passed by value and has no memory origin, which is
$`\mathsf{escapingReference}`: where a body first uses the function,
always, and at its own place, when what Mojo resolves first resolves
cleanly (`resolvesBefore`). Mojo finds such a parameter as it resolves the origin's
names in order, until a name it does not know, once it has resolved the
types of the parameters and the result, and before the other
parameters' conventions. Where a reference result is allowed, its type may
be $`\mathsf{None}`, but the body has no location of that type to return.
:::

:::readable MojoGrimoire.Check.originNames MojoGrimoire.Check.methodSignature (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: a method's signature.* A method's signature is resolved in this
order. For each parameter check the type, the `deinit` restriction
and the name, in that order. Then check the result and the names of its
origin, each a parameter, where a `read` $`\mathsf{Int}` or
$`\mathsf{Bool}` is rejected when that check is asked for. Next come the
remaining register-passable origins, then the receiver, then an operator
method's operand count and finally any result requirement.
A second operand of `__mlir_i1__` gives `arityMismatch` before Mojo
checks the result. In `def other(a: Nope)`, the unknown type takes
precedence over any receiver error. Likewise, an origin
on a `read` $`\mathsf{Int}` comes before a missing receiver or a wrong
number of operands. The remaining origin conventions are checked
with the body, after the receiver.
:::

:::readable MojoGrimoire.Check.resolvedFrom MojoGrimoire.Check.resolvedInOrder
*Definition: the structs resolved in declaration order.* Taking the
declarations in type order (`typeOrder`), each free function's signature and each
struct's declaration resolve the structs they reach, up to the first
declaration whose resolution fails. Those structs are resolved before a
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

:::readable MojoGrimoire.Check.methodResolution MojoGrimoire.Check.funResolution MojoGrimoire.Check.calleeResolution MojoGrimoire.Check.subscriptCallee MojoGrimoire.Check.resolvedEarly MojoGrimoire.Check.resolveCallee MojoGrimoire.Check.lateResolution (pin := MojoGrimoire.Check.inferredOperatorArity) (pin := MojoGrimoire.Check.malformedRepeat)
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
declaration is checked before `zz`. Only the operators that inference
calls (`inferredOperatorArity`) have the later resolution below. A
subscript, and a call by name of a getter or a setter, resolve it once
the receiver is typed, as `xs[zz][0]` reports `zz`. An operator, a value
called through its `__call__`, and a call by name of their methods, type
the operands first, as `-zz + u` and `S.__add__(s, zz)` report `zz`. A free function is resolved as at its
own place, its name, its `out` parameters, its signature, with the
structs that a list or an array in it reaches, and its conventions, and
then the names of its origin, where a `read` $`\mathsf{Int}` or
$`\mathsf{Bool}` is rejected. Then the remaining register-passable origins are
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
MojoGrimoire.Check.registerOrigins 543139154048157435

MojoGrimoire.Check.rejectedDependency 4074378831978677714

MojoGrimoire.Check.resolveStruct 11905823842026204871

MojoGrimoire.Check.resolveReached 2358794086127570018

MojoGrimoire.Check.resolveConformances 8227407086812345604

MojoGrimoire.Check.resolveParams 2087275070777312758

MojoGrimoire.Check.resolveSignature 8859326389082911009

MojoGrimoire.Check.checkOrigin 3711135750921415601

MojoGrimoire.Check.originNames 1977160257358076909

MojoGrimoire.Check.methodSignature 15465173252534193160

MojoGrimoire.Check.operatorArity 11012524014875023961

MojoGrimoire.Check.operatorMisfit 4719928097737715246

MojoGrimoire.Check.methodResolution 16943211174090315662

MojoGrimoire.Check.funResolution 1209621102047436614

MojoGrimoire.Check.calleeResolution 11558308626256371288

MojoGrimoire.Check.resolvedEarly 13767017208865608358

MojoGrimoire.Check.resolveCallee 9522956877267364383

MojoGrimoire.Check.lateResolution 4227208632450965044

MojoGrimoire.Check.structMisfit 10776345827205039381

MojoGrimoire.Check.resolvedFrom 711748836283772664

MojoGrimoire.Check.resolvedInOrder 11637553690447949400

MojoGrimoire.Check.subscriptCallee 15008275132665462168

MojoGrimoire.Check.methodResolution_inOrder 15010059704420904165

MojoGrimoire.Check.funResolution_inOrder 12046004595956075883

MojoGrimoire.Check.inferredOperatorArity 5601710039923366594

MojoGrimoire.Check.malformedRepeat 9456314396589147337
```
