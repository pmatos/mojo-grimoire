import VersoManual
import MojoGrimoire.Check.CollectionMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.CollectionMembers` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The members of the collections: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.flagNames MojoGrimoire.Check.collectionMembers?
*Definition: the members of collections and variants.* The lists give the members of `Dict`, `StringDict`,
`DictEntry`, `Set`, `Counter`, `Deque`, `LinkedList`, `BinaryHeap`, `BitSet`, `StaticTuple`, `IndexList` and
`Variant`, and what each is: a method, one declared several times, a constant, a type or a part of the value. All of them
have the three constants that say whether copying, moving or destroying a value does nothing of its own.
:::

```pins
MojoGrimoire.Check.flagNames 8436948420313203413

MojoGrimoire.Check.collectionMembers? 2494598759913142747
```
