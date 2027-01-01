import VersoManual
import MojoGrimoire.Comptime.Conformance
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a struct owes its traits: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.conditionHolds MojoGrimoire.Comptime.destroyed MojoGrimoire.Comptime.heldError MojoGrimoire.Comptime.declaredFields MojoGrimoire.Comptime.possibleTraits MojoGrimoire.Comptime.declaredIteration
*Rule: loops and fields.* `Iterable` promises `IteratorType` and asks for the method `__iter__`,
`IterableOwned` for `IteratorOwnedType` and `__iter__`, and `Iterator` for
`Element` and `__next__`, which may raise no error but `StopIteration`. A field
whose values cannot be destroyed makes a struct that does not opt out of
`Deinitable` `recursiveStruct`, or, when it
writes a destructor, `missingExplicitDestruction`. In a struct that is
`Deinitable` under a condition, the fields need to be so only where that holds.
What a case of a `union` or an `enum` holds must have a type that says how to
destroy it and how to move it, or the declaration is `invalidCase`. A case that
holds a value of the type itself makes it `recursiveStruct`.
:::

:::readable MojoGrimoire.Comptime.hasConditions MojoGrimoire.Comptime.unconditional MojoGrimoire.Comptime.headAgrees
*Rule: the head of a struct.* A trait that stands twice in the head has one
condition. The condition of a trait must prove that of each trait it inherits
that the head names as well. A trait that two others of the head inherit under
different conditions must be named itself. Anything else is `traitConformance`.
:::

:::readable MojoGrimoire.Comptime.declareDoubles
*Rule: one method from two traits.* A struct that has no method of its own where two
of its traits give one, a trait of the library included, is `traitConformance`. The
error stands where the struct does among the bodies of the methods of traits, after
the free functions. For a method of `Writable`, `Hashable`, `Equatable` or `Comparable` it
comes after the errors of the types in all bodies.
:::

:::readable MojoGrimoire.Comptime.addLate MojoGrimoire.Comptime.declaredConformances
*Rule: requirements where the condition holds.* A struct is checked once against
each of its traits, with the condition of the trait known, whether or not the
program uses it. Of its methods with the signature of a requirement, those whose
`where` is false there do not count, nor does one of an extension, unless an extension gives the trait. One must be left, whose `where` is proved.
If none is left the trait must give the method, and no other trait of the struct
may give the same one where both conditions can hold. Otherwise the struct is
`traitConformance`. If the struct writes no copy of its own, each field must be
copyable where the condition of `Copyable` holds, or it is `uncopyableField`.
These errors come after those of the types in all bodies.
:::

```pins
MojoGrimoire.Comptime.conditionHolds 3483252373244794127

MojoGrimoire.Comptime.destroyed 8263084626781099956

MojoGrimoire.Comptime.heldError 10294690219700746348

MojoGrimoire.Comptime.hasConditions 16948041332083700681

MojoGrimoire.Comptime.unconditional 5453257299723322062

MojoGrimoire.Comptime.headAgrees 1862478446932262253

MojoGrimoire.Comptime.addLate 16408523626414732111

MojoGrimoire.Comptime.declaredConformances 3868911875951065827

MojoGrimoire.Comptime.declaredFields 13652879446763456145

MojoGrimoire.Comptime.possibleTraits 14594148121082289976

MojoGrimoire.Comptime.declaredIteration 8710849108306378711

MojoGrimoire.Comptime.declareDoubles 4785315805550478634
```
