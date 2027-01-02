import VersoManual
import MojoGrimoire.Comptime.Requirements
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a struct gives its traits: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.selfOf MojoGrimoire.Comptime.boundSet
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

:::readable MojoGrimoire.Comptime.pairedParams MojoGrimoire.Comptime.meetsRequirement MojoGrimoire.Comptime.declaredRequirements MojoGrimoire.Comptime.noteMet
*Rule: methods with open types.* A method meets a requirement when it fits it
with the struct as `Self` and the struct's members as those of `Self`. If the
requirement has parameters in brackets, the method has as many, in the same
order: a type for a type, with the same bounds, and a value for a value of the
same type. Their names do not matter. A struct that conforms to a function type with parameters in brackets has a
`__call__` that fits it, or it is `traitConformance`. A method with a condition meets none. When the struct has
several methods of the name, a call through the trait runs the one that meets the requirement.
:::

:::readable MojoGrimoire.Comptime.startingDecorators
*Convention: whose member it is.* The extension that a method or an initializer comes from is known
before its declaration has its turn. So a constant above it finds the same members as one below it.
:::

:::readable MojoGrimoire.Comptime.memberKind MojoGrimoire.Comptime.clashingMembers MojoGrimoire.Comptime.timesNamed MojoGrimoire.Comptime.declaredBounds MojoGrimoire.Comptime.declaredNames
*Rule: one name in several traits.* Two traits may declare one member. When one
says that it is a type and the other a value, or they give it values of
different types, they clash: `duplicate`. A literal is a type of its own here,
so `comptime k: Int` and `comptime k = 5` clash. Two bounds never do. The error
is one of a trait that inherits both, or that declares the member again, of a
struct with a type parameter that has both, and of a function with such a
parameter that something names. It comes after all other errors.
:::

```pins
MojoGrimoire.Comptime.selfOf 17448611218911319212

MojoGrimoire.Comptime.boundSet 2750999929131553580

MojoGrimoire.Comptime.valueFits 2023103815844368209

MojoGrimoire.Comptime.fitsValue 6365795254194851191

MojoGrimoire.Comptime.fitsMember 15179768341611352688

MojoGrimoire.Comptime.declaredMembers 1930256010434872395

MojoGrimoire.Comptime.pairedParams 15365954988295086025

MojoGrimoire.Comptime.declaredRequirements 4769730877151862675

MojoGrimoire.Comptime.memberKind 17918644917542164974

MojoGrimoire.Comptime.clashingMembers 12653891056474940687

MojoGrimoire.Comptime.timesNamed 15719512869850154126

MojoGrimoire.Comptime.declaredBounds 15079036382972346391

MojoGrimoire.Comptime.declaredNames 7610124846766452301

MojoGrimoire.Comptime.meetsRequirement 8036892956877138271

MojoGrimoire.Comptime.noteMet 13864030991708756080

MojoGrimoire.Comptime.startingDecorators 4656509229127410986

```
