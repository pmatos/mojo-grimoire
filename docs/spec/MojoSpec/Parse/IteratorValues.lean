import VersoManual
import MojoGrimoire.Parse.IteratorValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Iterators as values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.pointingIterator MojoGrimoire.Parse.TyEnv.iteratorOver
*Rule: the iterator over an argument.* Over a place it holds a pointer to it, over a view the view, and over a value the
elements themselves. An iterator that a variable holds is copied when the variable gives it by name,
and moved after `^`. A struct that declares `Iterable` gives its own iterator.
:::

:::readable MojoGrimoire.Parse.iteratorKinds MojoGrimoire.Parse.TyEnv.iteratorValue
*Rule: a call that makes an iterator.* Outside the head of a loop it gives a value of the type for its kind,
which holds the iterators over its arguments. The function has a version that reads and one that owns, and the call
chooses between them as in a loop. `product` walks a place as one that may change, unless another
argument is the same place.
:::

:::readable MojoGrimoire.Parse.unboundedRange MojoGrimoire.Parse.entriesMethods MojoGrimoire.Parse.TyEnv.entriesCall?
*Rule: methods that make an iterator.* `d.keys()`, `d.values()` and `d.items()` give an iterator over the
dictionary `d`, whose elements may change when `d` may. `r.__reversed__()` of a range is `reversed(r)`. The
iterator `reversed(r)` of a range of floating-point numbers has no bounds: to ask for them is
`violatedConstraint`.
:::

:::readable MojoGrimoire.Parse.walkedPlace MojoGrimoire.Parse.iterCall MojoGrimoire.Parse.TyEnv.iterValue?
*Rule: `iter`, `List`, `any` and `all`.* `iter(x)` takes a list, an array, a view, a dictionary, a set, an
`Optional` or an iterator. `List(it)` and `List[T](it)` give the list of the
elements of a copy of `it`, where `T` is the type of the elements. An iterator that cannot be copied is
`noMatchingInit` there. `any(it)` and `all(it)` walk a copy too.
:::

:::readable MojoGrimoire.Parse.TyEnv.listMade
*Rule: a list made from other elements.* `List[T](x)` copies the elements of $`x`. An iterator that
a variable could hold is walked instead, and gives its elements.
:::

```pins
MojoGrimoire.Parse.TyEnv.listMade 10000000


MojoGrimoire.Parse.TyEnv.pointingIterator 4788059867511596797

MojoGrimoire.Parse.TyEnv.iteratorOver 14166096163994466256

MojoGrimoire.Parse.iteratorKinds 17033352169875297647

MojoGrimoire.Parse.TyEnv.iteratorValue 6440332420213312738

MojoGrimoire.Parse.unboundedRange 1890763754774463103

MojoGrimoire.Parse.entriesMethods 8359637419769544974

MojoGrimoire.Parse.TyEnv.entriesCall? 3552126653942826825

MojoGrimoire.Parse.walkedPlace 383376770327080640

MojoGrimoire.Parse.iterCall 4599930450959354962

MojoGrimoire.Parse.TyEnv.iterValue? 6766861547172207402
```
