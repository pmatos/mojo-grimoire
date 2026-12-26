import VersoManual
import MojoGrimoire.Comptime.IteratorTrait
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Iterators in generic code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.iteratorSources MojoGrimoire.Comptime.boundIterators MojoGrimoire.Comptime.boundsIterator MojoGrimoire.Comptime.withIteratorTrait
*Rule: a type parameter bounded by `Iterator`.* With `I: Iterator`, `I.Element` is the
type of what the iterator gives, and `it.__next__()` gives one or raises `StopIteration`.
The call needs a `mut` place. Nothing more is known of `I.Element`: a value of it must be
given away, and is not printed. As for any trait, a struct that names `Iterator` must have both. An `Iterator` has no
`__iter__`, so `for x in it` is `missingMethod`: a loop asks for an `Iterable`.
```
def first[I: Iterator](mut it: I) raises StopIteration -> I.Element:
    return it.__next__()
```
A program may declare a trait `Iterator` of its own, and then this one is not there.
:::

:::readable MojoGrimoire.Comptime.asIter
*Rule: a type parameter bounded by `Iterable` or `IterableOwned`.* With `X: Iterable`, `for x in xs` walks a value
of the type `X`, and `xs.__iter__()` gives an iterator over it of the type
`X.IteratorType[origin_of(xs)]`, as `iter(xs)` does. With `X: IterableOwned` it is `for x in xs^`, and the
iterator has the type `X.IteratorOwnedType`. The lists, arrays, ranges, dictionaries, sets, optional
values and iterators of the library conform to both. The elements are of a type of which nothing is
known, so a loop needs a claim that they can be destroyed:
```
def count[X: Iterable](xs: X) -> Int where conforms_to(
    X.IteratorType[origin_of(xs)].Element, Deinitable
):
    var n = 0
    for _ in xs:
        n += 1
    return n
```
Without the claim, or where it does not reach (`MojoGrimoire.Comptime.refuseElement`), the loop
is `missingExplicitDestruction`.
:::

```pins

MojoGrimoire.Comptime.boundsIterator 5565552022498748126

MojoGrimoire.Comptime.withIteratorTrait 7981360956565936299

MojoGrimoire.Comptime.iteratorSources 1124037349943220678

MojoGrimoire.Comptime.boundIterators 10016145400280486033

MojoGrimoire.Comptime.asIter 1624194930909827401
```
