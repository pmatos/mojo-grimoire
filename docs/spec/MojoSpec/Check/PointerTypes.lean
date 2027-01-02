import VersoManual
import MojoGrimoire.Check.PointerTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins in a signature" =>

:::moduleDocs
:::

The type of a parameter or of a result may name an origin by the parameters.
The result `Pointer[Int, origin_of(a)]` points to what the caller passes for
`a`, and `p.origin` is the origin of the pointer that the caller passes for
`p`. Each call puts the places of its arguments there.

:::readable MojoGrimoire.Check.PassedOrigin MojoGrimoire.Check.PassedOrigin.places MojoGrimoire.Check.bindOpen MojoGrimoire.Check.receiverOrigins MojoGrimoire.Check.callerRoot MojoGrimoire.Check.callerRoot? MojoGrimoire.Check.substOrigins
*Rule: the types of a call.* In the types of the parameters and of the result,
a call replaces each parameter in an origin by the places of its argument, and
each origin that the caller gives by that of the argument. A pointer to
a `ref` parameter can change its target when the argument can change. The
call of an initializer finds the origin parameters of the struct in the same way. A list
or an array of pointers for a parameter that is a list of them gives the origin of its elements.
The type
of the receiver of a library method names places of the caller, which stay as they
are: `p.unsafe_offset(1)` points into the variable that `p` points to, also when that
has the name of the method's parameter, `offset`, or is the `self` of the caller. So do the places in the origins that a
call names itself, `V[origin_of(a)].make(p)`.
:::

:::readable MojoGrimoire.Check.pointerNames
*Definition: the names of pointer types.* `MutPointer` can change its target,
`ImmPointer` can only read it, and `Pointer` is either.
:::

:::readable MojoGrimoire.Core.OriginPart.place MojoGrimoire.Core.OriginPart.below MojoGrimoire.Core.PointerOrigin.below
*Definition: the place that an origin names.* It is the variable and its
fields. An element stands for every element of its list. When a call passes a
place for the variable, the same path leads on from that place. A part of memory with an untracked
origin has that origin too.
:::

:::readable MojoGrimoire.Core.OriginPart.viewed MojoGrimoire.Check.pointedPlaces
*Definition: the places of a view.* The origin of `Span(xs)` is the elements of
the list `xs`. A use of the view is a use of the list.
:::

:::readable MojoGrimoire.Check.loopedOver? MojoGrimoire.Core.PointerOrigin.withoutEntries
*Rule: the origin of a loop variable.* The variable of a loop over a list stands
for an element, but its origin is that of the whole list. So it is for a loop over a dictionary. So a pointer to it has
the type `Pointer[T, origin_of(xs)]`, and a pointer to `xs[0]` is of another type.
With `for ref`, an assignment to the variable, or a call that takes it as `mut`,
is a change of the whole list, which invalidates every other reference, pointer and view into the list, but not
the variable itself. In

```
var v = Span(xs)
for ref x in xs:
    x = 5
print(v[0])
```

the last line is `invalidatedReference`. After `xs[0] = 5` it is not, and neither is
it after an assignment to a field, `x.a = 5`, or a loop that only reads `x`. In a
list of lists, `x[0] = 5` invalidates what refers into the inner lists.
:::

:::readable MojoGrimoire.Check.pointerConv
*Definition: how a pointer argument uses its target.* It counts as an access
that changes the target, unless the pointer or the type of the parameter only
reads.
:::

:::readable MojoGrimoire.Check.refOrigins MojoGrimoire.Check.methodKey MojoGrimoire.Check.namedParts
*Definition: the parts that an origin names.* An origin `a.x` in the result of a
function stands for the field `x` of what is passed for `a`, and `a[0]` for
the elements of what is passed. The origins written before the parameters,
`ref [o] a: T`, belong to the function or the method that the call names.
:::

:::readable MojoGrimoire.Check.omitsOrigin
*Definition: a struct by its name alone.* `V` leaves out the origins of a struct `V` with origin parameters, and `V[_]`
names them as left to the value.
:::

:::readable MojoGrimoire.Check.ownType MojoGrimoire.Check.ownDeinit
*Definition: the struct's own type.* In a struct with origin parameters, `Self`
is the struct with those parameters, `V[Self.o]`. This is the type of `self` in
its methods, its initializers and its destructor.
:::

:::readable MojoGrimoire.Check.inHeld
*Rule: a field with an origin parameter.* The type of a field or of a method of
the struct names the origin parameter `Self.o`. In a value of the type
`V[origin_of(a)]` it is `origin_of(a)`.
:::

:::readable MojoGrimoire.Check.narrowsHeld MojoGrimoire.Check.narrowedError? MojoGrimoire.Check.reachesHeld
*Rule: an origin that can change.* A parameter `[o: MutOrigin]` of a struct takes no
origin that only reads, nor one of a parameter `[o: Origin]` or `[o: ImmOrigin]`. A type that a program writes
with such an origin is `typeMismatch`. It makes no difference whether it is in a signature, in a field, in a
local variable or before the arguments of an initializer, and whether it is a part of a tuple, an `Optional`, a list, a
dictionary or another struct with a type parameter that holds such a value. Inside that struct the type `T` may be any: the
type that is written for `T` has the error. The same holds for the origin of a `ref` parameter, `-> V[origin_of(x)]`, since a caller may pass a
place for `x` that cannot change. An origin that only reads, given by a place before the arguments of an initializer, is
`noMatchingInit`.
:::

```pins
MojoGrimoire.Core.OriginPart.below 8294500819164228227

MojoGrimoire.Check.refOrigins 15151197226096174991

MojoGrimoire.Check.omitsOrigin 8125763732990641270

MojoGrimoire.Check.methodKey 3690908296505940271

MojoGrimoire.Check.namedParts 2374227566469455708

MojoGrimoire.Check.PassedOrigin 3132438665685306061

MojoGrimoire.Check.bindOpen 9977260741783459509

MojoGrimoire.Check.receiverOrigins 12842336568821791629

MojoGrimoire.Check.substOrigins 7546462843322499009

MojoGrimoire.Check.pointerNames 13576386518436498827

MojoGrimoire.Core.OriginPart.place 7023206841056085162

MojoGrimoire.Check.pointerConv 10582296006097098365

MojoGrimoire.Check.ownType 6169675485192229937

MojoGrimoire.Check.ownDeinit 14458682588099570613

MojoGrimoire.Check.inHeld 14439538875558744537

MojoGrimoire.Check.reachesHeld 2997353654405468956

MojoGrimoire.Core.OriginPart.viewed 13089532790299610602

MojoGrimoire.Check.pointedPlaces 9495768056216251036

MojoGrimoire.Check.loopedOver? 4800713883809749966

MojoGrimoire.Check.narrowsHeld 16861529236917747362

MojoGrimoire.Check.narrowedError? 16483467451513285485

MojoGrimoire.Check.PassedOrigin.places 970256174701725577

MojoGrimoire.Check.callerRoot 14279799183146303299

MojoGrimoire.Check.callerRoot? 16886081252960546896

MojoGrimoire.Core.PointerOrigin.below 8304294071694547141

MojoGrimoire.Core.PointerOrigin.withoutEntries 194859860867666214
```
