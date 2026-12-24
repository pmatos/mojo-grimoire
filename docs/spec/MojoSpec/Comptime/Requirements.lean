import VersoManual
import MojoGrimoire.Comptime.Requirements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a struct gives its traits: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Own MojoGrimoire.Comptime.selfOf MojoGrimoire.Comptime.boundSet
*Definition: equal bounds.* Two bounds are the same when they name the same
traits, with those that these inherit. Their order and a name for a combination
do not matter.
:::

:::readable MojoGrimoire.Comptime.valueFits MojoGrimoire.Comptime.fitsValue MojoGrimoire.Comptime.fitsMember MojoGrimoire.Comptime.declaredMembers
*Rule: members.* For each member that a trait of a struct asks for, the struct
has a value, its own or one that a trait gives. An associated type needs the
traits of its bound, and a value converts to the type of the member. Where the
trait writes a value and no type, the struct has that value. A bound that the
struct writes itself is at least as strong. A struct where one of these fails is
`traitConformance`, and so is one that takes a member for which two traits have
a value.
:::

:::readable MojoGrimoire.Comptime.pairedParams MojoGrimoire.Comptime.declaredRequirements
*Rule: methods with open types.* A method meets a requirement when it fits it
with the struct as `Self` and the struct's members as those of `Self`. If the
requirement has parameters in brackets, the method has as many, in the same
order: a type for a type, with the same bounds, and a value for a value of the
same type. Their names do not matter. A method with a condition meets none.
:::

:::readable MojoGrimoire.Comptime.memberKind MojoGrimoire.Comptime.clashingMembers MojoGrimoire.Comptime.timesNamed MojoGrimoire.Comptime.declaredBounds MojoGrimoire.Comptime.declaredNames
*Rule: one name in several traits.* Two traits may declare one member. When one
says that it is a type and the other a value, or they give it values of
different types, they clash: `duplicate`. A literal is a type of its own here,
so `comptime k: Int` and `comptime k = 5` clash. Two bounds never do. The error
is one of a trait that inherits both, or that declares the member again, of a
struct with a type parameter that has both, and of a function with such a
parameter that something names. It comes after all other errors. Two members of
one declaration may not have one name either: `duplicate`.
:::

```pins
MojoGrimoire.Comptime.Own 16539944587856765676

MojoGrimoire.Comptime.selfOf 17448611218911319212

MojoGrimoire.Comptime.boundSet 2750999929131553580

MojoGrimoire.Comptime.valueFits 2023103815844368209

MojoGrimoire.Comptime.fitsValue 11986233148082108501

MojoGrimoire.Comptime.fitsMember 7516313755777402457

MojoGrimoire.Comptime.declaredMembers 8669680277964436561

MojoGrimoire.Comptime.pairedParams 15365954988295086025

MojoGrimoire.Comptime.declaredRequirements 6181158514240023579

MojoGrimoire.Comptime.memberKind 17918644917542164974

MojoGrimoire.Comptime.clashingMembers 12653891056474940687

MojoGrimoire.Comptime.timesNamed 11849415851899693491

MojoGrimoire.Comptime.declaredBounds 15079036382972346391

MojoGrimoire.Comptime.declaredNames 2866032208621145109
```
