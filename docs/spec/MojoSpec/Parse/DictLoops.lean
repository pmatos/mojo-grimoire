import VersoManual
import MojoGrimoire.Parse.DictLoops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Loops over dictionaries, sets and deques" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.DictPart MojoGrimoire.Parse.DictPart.ofMethod? MojoGrimoire.Parse.DictTraversal MojoGrimoire.Parse.dictTraversal? MojoGrimoire.Parse.visited?
*Definition: what a loop visits.* A loop over $`d` or `d.keys()` visits the
keys, one over `d.values()` the values, and one over `d.items()` the pairs,
whose parts are `key` and `value`. `reversed` of any of them goes backwards.
`d.take_items()` moves the pairs out of $`d`. A loop over a set visits its
elements, and does not go backwards. A loop over a counter visits what one over a dictionary does.
One over a deque or a linked list visits the elements in order, and backwards for `reversed(d)` of a
deque and `d.__reversed__()` of a linked list.
:::

:::readable MojoGrimoire.Parse.TyEnv.borrowedDictLoop
*Rule: a loop that borrows.* Its start ends other references into the values of the dictionary
(`MojoGrimoire.Check.startVisit`). Each round finds the next key in the order in
which the keys were first stored, among as many as the dictionary had when
the loop began. A plain loop variable is a reference that cannot change what
it refers to. With `ref` it can where the dictionary can change, which one that no variable holds cannot. A pointer to
either has the origin of the whole dictionary. With `var`
it is an implicit copy, so a pair, which has none, is `implicitCopy`, and so
is a key or a value whose type has none. The elements of a deque or a linked list come in
their own order, by the same rule.
:::

:::readable MojoGrimoire.Parse.callRoot? MojoGrimoire.Parse.TyEnv.holdPlace
*Rule: the dictionary or the set is found once.* What the loop visits is evaluated once,
before the first round. A loop over `xs[f()].values()` calls $`f` once, and
one over `xs[i]` stays on the same dictionary when $`i` changes. When a call
gives the value that the dictionary lies in, as in `make().d.items()`, that
value lives until the loop ends and cannot change, so a `ref` variable cannot
change an element of it, and `take_items` is `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.TyEnv.dictLoop?
*Rule: a loop that owns.* A loop over the transfer `s^` of a set moves each element out before its
round. So does one over a transferred deque or linked list. A loop over `d^`, or over a dictionary that a call
gives, moves each key out before its round and destroys the value. The dictionary of a
`**k` keeps all its pairs until such a loop ends, and `reversed` does not take its keys. The key
dies when its round ends, and the pairs that are left die when the loop is
left. `for e in d.take_items()` moves out whole pairs in the same way, and
those that are left stay in $`d`. Other traversals of a dictionary that a
call gives keep it whole until the loop ends. A loop that borrows a
dictionary, a deque or a linked list whose entries cannot be copied is a `violatedConstraint`, but only in a
function that the program calls. In generic code, where it is
the type of a type parameter that may have no copies, only two forms ask for them: `d.values()`
is `unprovenConstraint`, and `reversed` of the keys of $`d` or of a deque is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.visitsOpenPairs
*Rule: pairs of a type parameter.* In a function with a type parameter $`K`, the pairs of a
`Dict[K, V]` have types that its instances give. So a program in which such a function
visits `d.keys()`, `d.values()` or `d.items()` is read as one with compile-time code.
:::

```pins
MojoGrimoire.Parse.visitsOpenPairs 1879572637588148465

MojoGrimoire.Parse.DictPart 14727901286082798699

MojoGrimoire.Parse.DictPart.ofMethod? 4327060682991840916

MojoGrimoire.Parse.DictTraversal 13278305611962870651

MojoGrimoire.Parse.dictTraversal? 9395119626181700828

MojoGrimoire.Parse.visited? 6844998186458706463

MojoGrimoire.Parse.TyEnv.borrowedDictLoop 567532029483265890

MojoGrimoire.Parse.TyEnv.dictLoop? 7653587957692595842

MojoGrimoire.Parse.callRoot? 7986090297152103722

MojoGrimoire.Parse.TyEnv.holdPlace 4716332413989904678
```
