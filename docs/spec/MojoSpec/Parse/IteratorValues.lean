import VersoManual
import MojoGrimoire.Parse.IteratorValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Iterators as values" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.pointerTo MojoGrimoire.Parse.copyableOnly MojoGrimoire.Parse.TyEnv.pointingIterator MojoGrimoire.Parse.TyEnv.iteratorOver
*Rule: the iterator over an argument.* Over a place it holds a pointer to it, over a view the view, and over a value the
elements themselves. So an iterator over `s.split()` owns the list, whose views name what they show. An iterator that a variable holds is copied when the variable gives it by name to the version that reads,
and moved after `^`. The version that owns copies it only if its type can be copied implicitly. A struct that declares `Iterable` gives its own iterator.
The elements of a list, an array and a view must be of a type that can be copied: with others the call is
`violatedConstraint`. Of a type parameter that is not asked.
:::

:::readable MojoGrimoire.Parse.iteratorKinds MojoGrimoire.Parse.TyEnv.iteratorValue MojoGrimoire.Parse.TyEnv.unkeptValue
*Rule: a call that makes an iterator.* Outside the head of a loop it gives a value of the type for its kind,
which holds the iterators over its arguments. The function has a version that reads and one that owns, and the call
chooses between them as in a loop. `product` walks a place as one that may change, unless another
argument is the same place. A statement that only makes an iterator, such as `s.__reversed__()`, makes the value and drops it.
The index of a constant vector is an error only where it is used, so a statement may drop it.
:::

:::readable MojoGrimoire.Parse.TyEnv.givenIterator MojoGrimoire.Parse.givenIterators
*Rule: iterators as arguments.* The function evaluates all its arguments first. Then it takes the iterators among them, from the
first to the last: the version that reads copies each, and the one that owns moves each. So `it` in
`zip(it, f())` is copied after `f()` returns, and an iterator without a name that is only read dies after the call.
When the version that reads is given `it^`, it borrows `it`, which stays initialized. The type of a `zip` names the
iterators that it copied by `copy()`, and they live as long as the `zip` does.

An `Optional` is given as it is. The function makes the iterator over it, once all arguments are there, from a copy
or from the `Optional` that it owns. A `zip` that copies one names it, so it lives as long as the `zip`.
:::

:::readable MojoGrimoire.Parse.unboundedRange MojoGrimoire.Parse.entriesMethods MojoGrimoire.Parse.wrongEntriesCall MojoGrimoire.Parse.TyEnv.entriesCall?
*Rule: methods that make an iterator.* `d.keys()`, `d.values()` and `d.items()` give an iterator over the
dictionary `d`, whose elements may change when `d` may. `d.values()` asks for values that can be copied:
with others it is a `violatedConstraint`, or unproven for a type parameter. None of the three takes an argument (`arityMismatch`). `r.__reversed__()` of a range is `reversed(r)`, and
`s.__iter__()` of a view, an array, a dictionary, a set
or an optional value is `iter(s)`. The
iterator `reversed(r)` of a range of floating-point numbers has no bounds: to ask for them is
`violatedConstraint`. So it is for the range itself. Both bounds of a range of integers are its length.
:::

:::readable MojoGrimoire.Parse.walkedPlace MojoGrimoire.Parse.iterCall MojoGrimoire.Parse.TyEnv.iterValue?
*Rule: `iter`, `List`, `any` and `all`.* `iter(x)` takes a list, an array, a view, a dictionary, a set, an
`Optional` or an iterator. `List(it)` and `List[T](it)` give the list of the
elements of a copy of `it`, where `T` is the type of the elements. An iterator that cannot be copied is
`noMatchingInit` there. `any(it)` and `all(it)` walk a copy too. `List(x)` of a dictionary, a set or an
`Optional` walks it by `walkedSource`, where the copies and moves of its elements can be seen.
:::

:::readable MojoGrimoire.Parse.givesKeys
*Rule: keys of a type parameter.* In a function with a parameter `T`, `List(e)` of a `Dict[T, V]`, of a `Set[T]` or of the
iterator over the keys of one is `unprovenConstraint`, whatever traits bound `T`: that a key can be copied is
known only of a `T` with the bound `KeyElement`, by that name. `d.items()`, `d.values()`,
`enumerate(d.keys())` and a comprehension over the keys give lists.
:::

```pins
MojoGrimoire.Parse.TyEnv.pointingIterator 227409305634364045

MojoGrimoire.Parse.TyEnv.iteratorOver 18158438117236389965

MojoGrimoire.Parse.iteratorKinds 17033352169875297647

MojoGrimoire.Parse.TyEnv.iteratorValue 3535269608239303312

MojoGrimoire.Parse.unboundedRange 1890763754774463103

MojoGrimoire.Parse.entriesMethods 8359637419769544974

MojoGrimoire.Parse.TyEnv.entriesCall? 17436214904201225969

MojoGrimoire.Parse.walkedPlace 383376770327080640

MojoGrimoire.Parse.iterCall 4599930450959354962

MojoGrimoire.Parse.TyEnv.iterValue? 13898422910429090844

MojoGrimoire.Parse.TyEnv.pointerTo 7730599194976946958

MojoGrimoire.Parse.TyEnv.givenIterator 13858738893573199544

MojoGrimoire.Parse.givenIterators 4826943502849119376

MojoGrimoire.Parse.TyEnv.unkeptValue 17912578843092343941

MojoGrimoire.Parse.copyableOnly 16336514374894196331

MojoGrimoire.Parse.givesKeys 2891986006109860183

MojoGrimoire.Parse.wrongEntriesCall 9922555159038507335
```
