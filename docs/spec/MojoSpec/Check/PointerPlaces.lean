import VersoManual
import MojoGrimoire.Check.PointerPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The origin of a place" =>

:::moduleDocs
:::

The type of a pointer names the place that it is made of. So the type of
`Pointer(to=x)` depends on the variables in scope, and that of a call on its
arguments.

:::readable MojoGrimoire.Check.Located MojoGrimoire.Check.OriginEnv MojoGrimoire.Check.Located.below MojoGrimoire.Check.Located.element MojoGrimoire.Check.Located.shown MojoGrimoire.Check.Located.owned MojoGrimoire.Check.Located.held MojoGrimoire.Check.isIterator MojoGrimoire.Check.Located.join
*Definition: a place and its parts.* A place has a type and an origin, and it
can change or not. A field, and an element of a list, add a step to the origin.
An element of an array has the origin of the array, and the target of a pointer
has the origin of the pointer. An element that a view shows has the origin of
the view, and one that a loop gives has the origin of the list. What an optional
value holds is an element of it, and so is what an `OwnedPointer` owns. A view of the
bytes of a String shows elements of the String.
:::

:::readable MojoGrimoire.Check.placeAt MojoGrimoire.Check.exprAt MojoGrimoire.Check.exprTyAt MojoGrimoire.Check.elemTyAt MojoGrimoire.Check.passedArgs
*Rule: the origin of an expression.* A variable is its own place, and a
reference stands for the places that it is bound to. A call that returns a
reference gives the places that the arguments named by its origin have. A
literal or another value that no variable holds is a place of its own, which a
pointer can only read. A literal of several pointers has elements of one type,
whose origin has the places of all. The arguments of a call are matched with its
parameters in order, each with its origin. A view of a text shows its bytes, as one of a list
shows its elements.
:::

:::readable MojoGrimoire.Check.Located.passedTy MojoGrimoire.Check.argTyAt
*Rule: a view passed by reference.* A `ref` or `mut` parameter of the type `Span[T, o]`,
where $`o` is a parameter of the function, takes the place of any view of elements of type
$`T`, and $`o` is the origin of that view. A generic parameter `ref x: T` given a view is such
a parameter.
:::

:::readable MojoGrimoire.Check.eachPart MojoGrimoire.Check.bytesStep MojoGrimoire.Check.PassedOrigin.viewed MojoGrimoire.Check.partAt MojoGrimoire.Check.Located.givenTo
*Rule: the origin of a view of a text.* A view of a `String` has the bytes of the
text as its origin, and can only read them. The view of the bytes themselves, `s.as_bytes()`, has the same origin,
and can change them where the program can change $`s`. A part of a view has the origin of
that view. The same holds for a pointer to the bytes that a view of a text shows. A view of a literal has the static origin, which never ends.
In `[w.strip() for w in words]` the name $`w` stands for every element of `words`, and the views have
the origin `words["bytes"]`: a change of the list ends them, and `words[0] = "z"` does not. A view of
`words[0]` itself has the origin `words["element"]["bytes"]`, which the assignment ends. A program
cannot use a view with one of these origins where the other is expected.
:::

:::readable MojoGrimoire.Check.passedKind MojoGrimoire.Check.referred MojoGrimoire.Check.ownOrigins MojoGrimoire.Check.Signature.settled
*Rule: what a call passes.* A parameter passed `mut`, and a `var` parameter,
can be changed through a pointer to it. A `read` parameter can only be read.
A pointer to a `ref` parameter can do what the caller can do. A value that the
call takes over is gone when the call ends. A reference with the origin
`ref [a.x]` is into the field `x` of what is passed for `a`, and one with the
origin of a pointer parameter is into what the pointer points to. One with an
untracked origin names no place, whatever is passed, and neither does one into an argument that has an
untracked origin itself.

The type of a parameter may name another parameter, as in `def g(ref a: Int, p: ImmPointer[Int, origin_of(a)])`. Then
the pointer must have the origin of what is passed for $`a`, a `ref` parameter. When $`a` is passed in another way,
its origin is its own, and each pointer passed for $`p` is a `typeMismatch`.
:::

:::readable MojoGrimoire.Check.Located.got MojoGrimoire.Check.Located.pointee MojoGrimoire.Check.Located.subscript MojoGrimoire.Core.OriginPart.resolve MojoGrimoire.Check.resolveOrigins
*Rule: a written origin.* `origin_of(p, …)` is the set of the origins of the
places that it names. A reference in it stands for what it is bound to,
`q[]` for the target of the pointer `q`, and `q.origin` for the origin of `q`. An index names every element, once
it is one that a subscript may have. That of a dictionary, or of a struct of the program, names what the reference
that `__getitem__` returns does.
Unless the type says otherwise, the pointer can change its target when each of
these places can change. For the owner of a value, `o[]` is the place that its method `__getitem__`
refers to: the value that an `OwnedPointer` owns is a part of `o`, and the origin of the value that an
`ArcPointer` shares is that of `o` itself.
:::

```pins
MojoGrimoire.Check.Located 14284840258835151347

MojoGrimoire.Check.OriginEnv 11596591183919807194

MojoGrimoire.Check.Located.below 14509759448455072853

MojoGrimoire.Check.Located.element 8926804580186848712

MojoGrimoire.Check.Located.held 8401701068392790915

MojoGrimoire.Check.isIterator 678780413462419971

MojoGrimoire.Check.Located.join 2515578781658185622

MojoGrimoire.Check.placeAt 4761738339058802045

MojoGrimoire.Check.exprAt 2761133203322884933

MojoGrimoire.Check.exprTyAt 17107837134950058855

MojoGrimoire.Check.elemTyAt 12184528933862307497

MojoGrimoire.Check.passedKind 9882600311808043552

MojoGrimoire.Check.passedArgs 2570120892246822584

MojoGrimoire.Check.referred 9952606184077978756

MojoGrimoire.Check.Signature.settled 17869259719999775469

MojoGrimoire.Core.OriginPart.resolve 11589980601608532354

MojoGrimoire.Check.resolveOrigins 4602272202889461268

MojoGrimoire.Check.Located.shown 5936936558128737847

MojoGrimoire.Check.Located.owned 8355683315601536628

MojoGrimoire.Check.PassedOrigin.viewed 8026649469074559289

MojoGrimoire.Check.partAt 10238747113167944497

MojoGrimoire.Check.Located.givenTo 11245984199133326551

MojoGrimoire.Check.Located.pointee 16600218771543712250

MojoGrimoire.Check.Located.passedTy 6159099546671323286

MojoGrimoire.Check.argTyAt 11546138470215446910

MojoGrimoire.Check.ownOrigins 10364720629350017377

MojoGrimoire.Check.Located.got 2201494654436270614

MojoGrimoire.Check.eachPart 731065527482652232

MojoGrimoire.Check.bytesStep 5208285533271166412

MojoGrimoire.Check.Located.subscript 7851828559892078603
```
