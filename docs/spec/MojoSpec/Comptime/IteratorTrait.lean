import VersoManual
import MojoGrimoire.Comptime.IteratorTrait
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Iterators in generic code: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.iteratorSource MojoGrimoire.Comptime.boundsIterator MojoGrimoire.Comptime.withIteratorTrait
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

```pins

MojoGrimoire.Comptime.iteratorSource 5959165182920765371

MojoGrimoire.Comptime.boundsIterator 1140456907956209545

MojoGrimoire.Comptime.withIteratorTrait 13568642032993936518
```
