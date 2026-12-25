import VersoManual
import MojoGrimoire.Core.Origin
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins" =>

:::moduleDocs
:::

A pointer's type says which values the pointer may point to. It names them
by an origin.

:::readable MojoGrimoire.Core.OriginStep MojoGrimoire.Core.IndexPart MojoGrimoire.Core.OriginPart MojoGrimoire.Core.OriginStep.key MojoGrimoire.Core.OriginPart.key
*Definition: places in an origin.* A place in an origin is a variable and a
path of steps to a part of its value. A step is a field or an element of a
list. The position of the element is not recorded, so every element of a list
has the same place. An element of an array has the place of the array itself.

A program may also write a subscript, the target of a pointer, `p[]`, and the
origin of a pointer, `p.origin`. They stand for the places that they lead to. Of the index of
the subscript only the names in it are kept, each with what it stands for there: a number, a value with elements,
a function, or an argument. An
origin parameter `[o: MutOrigin]` or `[o: ImmOrigin]` also says whether the place
may change.
:::

:::readable MojoGrimoire.Core.PointerKind
*Definition: what a pointer may do.* A pointer can change its target or can
only read it. In the signature of a function it may depend on what the caller
passes: a pointer to a `ref` parameter can change its target when the caller's
place can change. When a program does not say, the place that the pointer is
made of decides.
:::

:::readable MojoGrimoire.Core.PointerOrigin MojoGrimoire.Core.OriginPart.insert MojoGrimoire.Core.PointerOrigin.of MojoGrimoire.Core.PointerOrigin.places
*Definition: origins.* An origin is a set of places. Their order in the text
has no meaning: `origin_of(a, b)` and `origin_of(b, a)` are one origin. Three
origins name no variable. An untracked origin says nothing about what the
target is. The origin `ImmStaticOrigin` is that of values that live as long as
the program. A pointer with one of the origins `MutAnyOrigin` and
`ImmAnyOrigin` may point to any value. In a type, `_` leaves the origin to the
value.
:::

:::readable MojoGrimoire.Core.OriginPart.bare MojoGrimoire.Core.OriginPart.canChange? MojoGrimoire.Core.originRoots
*Definition: a place without its access.* A place in an origin belongs to one
variable, the root of its path. What an origin says about changes
to a place is no part of the place. Two origins name the same place when their
variables and their paths are the same, whatever they say of changes.
:::

:::readable MojoGrimoire.Core.untrackedResults MojoGrimoire.Core.sharedOrigin MojoGrimoire.Core.readsUntracked
*Definition: results with an untracked origin.* A function with the result
`-> ref[MutUntrackedOrigin] T` gives a reference that may change its target, and
one with `-> ref[ImmUntrackedOrigin] T` a reference that only reads. The
reference keeps no variable alive. The value of an `ArcPointer` has an origin that
no program can write: a reference to it may change it, also through an owner
that is only read.
:::

:::readable MojoGrimoire.Core.OriginPart.within
*Definition: a place within another.* A place is within itself, and a field is
within the value that holds it. An element of a list is not within the list,
because the list leaves its elements behind when it moves them to new storage.
The value that an optional value holds is not within it either. Nor is a field of an
element within the place of the elements, `origin_of(xs[0])`.
:::

:::readable MojoGrimoire.Core.openRoot MojoGrimoire.Core.originName? MojoGrimoire.Core.isOpenRoot
*Definition: an origin that the caller gives.* A parameter
`p: Pointer[T, _]` takes a pointer of any origin. In the function, that origin
is a place of its own, which no variable has. An origin parameter
`[o: Origin]` is one too.
:::

:::readable MojoGrimoire.Core.consumedRoot
*Definition: a value that a call took.* A `var` parameter ends with its call.
A pointer that a function returns to such a parameter points to nothing. Any use
of it is `uninitializedUse`.
:::

:::readable MojoGrimoire.Core.PointerKind.join MojoGrimoire.Core.PointerKind.join.insert MojoGrimoire.Core.PointerOrigin.join
*Definition: one of two pointers.* What `p if c else q` gives may point to
the places of both pointers, and can change its target only when both can. An
untracked origin adds no place.
:::

```pins
MojoGrimoire.Core.sharedOrigin 13061852760326365911

MojoGrimoire.Core.OriginStep 17765225267869432154

MojoGrimoire.Core.originRoots 8103913034186189651

MojoGrimoire.Core.OriginPart.bare 12522660784760601060

MojoGrimoire.Core.OriginPart.canChange? 9173197553304299761


MojoGrimoire.Core.OriginPart 15714029345098818717

MojoGrimoire.Core.OriginStep.key 13289213728394172688

MojoGrimoire.Core.OriginPart.key 6045108802078651259

MojoGrimoire.Core.PointerKind 9528861889631943852

MojoGrimoire.Core.PointerOrigin 17859317782945966216

MojoGrimoire.Core.OriginPart.insert 6317168116085228253

MojoGrimoire.Core.PointerOrigin.of 3800027878462718944

MojoGrimoire.Core.PointerOrigin.places 2485792345815616495

MojoGrimoire.Core.OriginPart.within 17799677085971471417

MojoGrimoire.Core.openRoot 8772298010494413385

MojoGrimoire.Core.originName? 6076425599008941164

MojoGrimoire.Core.isOpenRoot 12189620433583853399

MojoGrimoire.Core.consumedRoot 6148396780223714908

MojoGrimoire.Core.PointerKind.join 6246020359991026375

MojoGrimoire.Core.PointerKind.join.insert 10820318845087569662

MojoGrimoire.Core.PointerOrigin.join 3561543175849544154

MojoGrimoire.Core.untrackedResults 1151407391860701247

MojoGrimoire.Core.readsUntracked 3378537165149793701

MojoGrimoire.Core.IndexPart 8405690628730569409
```
