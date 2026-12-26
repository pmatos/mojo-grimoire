import VersoManual
import MojoGrimoire.Check.PointerCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a call may change through a pointer" =>

:::moduleDocs
:::

A list may move its elements when it changes, so a change of a list ends each
reference to one of its elements. A call can change a list through a pointer that it is given. No call
is looked into: what counts is the type of the value that it is given.

```
var t = (Pointer(to=xs), 3)
ref x = xs[0]
print(t[1])    # t[1] is a call that is given t
print(x)       # error: x is no longer valid
```

:::readable MojoGrimoire.Check.reachedPlaces MojoGrimoire.Check.fieldShape MojoGrimoire.Check.reachedBy MojoGrimoire.Check.reachThrough
*Rule: what a call may change through a value.* The type of a value names the places that the
pointers in it lead to. A call that is given the value changes each of these places as a whole,
unless the pointer only reads. Such a change ends the references, the pointers and the views
into the elements of a list in that place. A reference to the place itself, or to a field of it that lies in
no list, stays valid. Where the pointers lead to a field of each element that a loop visits, the call changes
that field of any element.

A view counts as a pointer to the elements that it shows when these can hold
a list themselves. So `len(s)` for a view $`s` of the list `xs` of lists ends a reference to
`xs[0][0]`, but none to `xs[0]`. An empty list literal holds no pointer.
:::

:::readable MojoGrimoire.Check.reachedArgs
*Rule: arguments.* Each argument of a call counts, and so does its receiver, whatever the convention of the
parameter is.
:::

:::readable MojoGrimoire.Check.looksOnly MojoGrimoire.Check.reachedReceiver MojoGrimoire.Check.reachedCall
*Rule: calls that only look at the pointer.* These operations change nothing through the value itself:

- `p[]`, `p[i]`, the comparisons of two pointers, `p.unsafe_offset(n)`, `p.unsafe_bitcast[T]()` and
  `p.unsafe_origin_cast[o]()` for a pointer $`p`;
- `s[i]`, `s[i:j]`, `s.__len__()`, `s.unsafe_ptr()`, `==` and a test such as `if s` for a view $`s`;
- `xs.append(p)` and `xs.insert(i, p)` for a list of pointers;
- `t.__len__()` for a tuple $`t`.

What a pointer or a view leads to may hold pointers too, and these count. When $`q` points to a
pointer $`p` to `xs`, `q[]` ends the references to the elements of `xs`.
:::

:::readable MojoGrimoire.Check.storesValue MojoGrimoire.Check.callLocations
*Rule: storing a pointer in a dictionary.* `d[k] = p` and `d.setdefault(k, p)` take a pointer to what the values
of the dictionary `d` point to already. Any other method of `d` that is given one, such as
`d.get(k, p)` or `d.update(e)`, is `argumentExclusivity` when the pointers may change what they point to.
Storing `p` is a call that is given it all the same, so it ends the references to the elements of a list that `p` points to.
:::

:::readable MojoGrimoire.Check.reachedElement
*Rule: an element that is a pointer.* `ps[i]` is a call that is given the list, the array or the view `ps` of
pointers.
:::

:::readable MojoGrimoire.Check.partsHave MojoGrimoire.Check.copiesBits MojoGrimoire.Check.movesInRegisters MojoGrimoire.Check.copyCalls MojoGrimoire.Check.moveCalls MojoGrimoire.Check.reachWhen
*Rule: copies and moves that are calls.* The copy of a value is a call that is given the value,
unless it copies the bits of the value. It copies the bits when neither the type nor the type of a part has a
copy initializer of its own, and no part is a `String` or a list. A type that is
`RegisterPassable` is copied by a call all the same, unless it is `TrivialRegisterPassable`. A tuple or an
optional value is `RegisterPassable` when each value in it is. So `var u = t` is a call for a
tuple $`t` of a pointer and an `Int`, and none for a struct with these two
fields.

A move `t^` is a call unless the type is `RegisterPassable`.
:::

:::readable MojoGrimoire.Check.walksElements MojoGrimoire.Check.makesIterator MojoGrimoire.Check.reachedByCall
*Rule: iterators.* An iterator over a list, an array or a view passes in registers, so its copies and moves are no calls, and to ask it for an
element in a loop only reads the pointer that it holds. To make an iterator changes nothing either: after `e = enumerate(xs)` a reference
to `xs[0]` is valid, and after `next(e)` it is not. The iterator of `d.take_items()` is the exception: making it changes `d`.
:::

:::readable MojoGrimoire.Check.readsOnly MojoGrimoire.Check.convertPointer
*Rule: a pointer that only reads.* A pointer that may change its target becomes one that only reads
by a call, also where nothing is written, as in `var q: ImmPointer[T, o] = p`.
:::

:::readable MojoGrimoire.Check.heldValue
*Rule: a value of a type that names its origins.* A pointer written with its type is made of a value
that converts to that type, and so is a struct with origin parameters. The names in the type are checked before the value. For the name of
a struct that names no origin this is `invalidType`, or `unknownVariable` when no such struct is declared.
:::

:::readable MojoGrimoire.Check.preparedArgs MojoGrimoire.Check.prepareArgs
*Rule: before the call.* The copy of a place for a `var` parameter and the conversion to a pointer that only
reads are made after each argument has been located. So `f(xs[0], t)` with a reference to `xs[0]` is an error
when the parameter for $`t` is made by such a call.
:::

```pins
MojoGrimoire.Check.reachedPlaces 13049058470760593691

MojoGrimoire.Check.reachedBy 2113697851073097520

MojoGrimoire.Check.reachThrough 11536351382156551038

MojoGrimoire.Check.reachedArgs 13347393392938546534

MojoGrimoire.Check.looksOnly 12252838905472961750

MojoGrimoire.Check.reachedReceiver 10097039910222450645

MojoGrimoire.Check.reachedCall 10337976655557729128

MojoGrimoire.Check.reachedElement 14439724011625556703

MojoGrimoire.Check.partsHave 14629994746542791121

MojoGrimoire.Check.copiesBits 17198704610737748134

MojoGrimoire.Check.movesInRegisters 16792212928043430802

MojoGrimoire.Check.copyCalls 5531833200396927286

MojoGrimoire.Check.moveCalls 11306662664360364903

MojoGrimoire.Check.readsOnly 12660312626796714512

MojoGrimoire.Check.convertPointer 8414425502852344423

MojoGrimoire.Check.preparedArgs 4882175585655754198

MojoGrimoire.Check.prepareArgs 12243409060699079747

MojoGrimoire.Check.reachWhen 16355106249752622572

MojoGrimoire.Check.heldValue 5283936673530429796

MojoGrimoire.Check.walksElements 4056259058429243328

MojoGrimoire.Check.makesIterator 5153462712579367801

MojoGrimoire.Check.reachedByCall 11199136243348709226

MojoGrimoire.Check.fieldShape 5238616207482180165

MojoGrimoire.Check.storesValue 3140278181741637001

MojoGrimoire.Check.callLocations 7898546803483903115
```
