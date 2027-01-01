import VersoManual
import MojoGrimoire.Check.Rounds
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Rounds`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The rounds: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.leastFailing MojoGrimoire.Check.neededBefore MojoGrimoire.Check.resolveBody
*Rule: a body.* The statements of a body are taken in the order of the text.
Each has what it needs looked at first, and then its own error. An unknown
name has its place among the needs of its statement, so in `f(zz, g(1))` the
unknown `zz` comes before an error in the signature of `g`, and after one in
the signature of `f`. A field read from the name of its struct, `S.x`, is an
unknown name too, but only a look at what `S` holds shows that, so an error there
comes first. A name that every program has in scope is never unknown,
so a use of one that this specification does not cover hides no later error.
:::

:::readable MojoGrimoire.Check.resolveCheck MojoGrimoire.Check.checkRunner MojoGrimoire.Check.runTurns
*Rule: a check of compile-time code.* A check runs once, when something first
needs it or at its turn. The check of a constant of a struct needs what the
struct holds before anything else. The functions that a `lambda` in a default value makes are
checked last, with that value.
:::

:::readable MojoGrimoire.Check.membersByName MojoGrimoire.Check.memberBody MojoGrimoire.Check.withMemberBody
The members of a struct are taken by name: all methods of one name stand at
the first of them. The constants of the struct stand among them, each at its
own place.
:::

:::readable MojoGrimoire.Check.firstRound
*Rule: the first round.* What no use has brought forward is looked at in
rounds, each in the order of the text. In the first, a function has its
signature looked at, then its body, and then its decorators that mean nothing,
one overload after the other, and a struct its traits and what it holds. A
trait that declares a field is an error here, whatever the type of the field. Then
comes a constant that a trait declares twice, or beside a method of its name:
for the trait itself, and for each struct that has it.
:::

:::readable MojoGrimoire.Check.resolveDefaults MojoGrimoire.Check.memberParts MojoGrimoire.Check.secondRound
*Rule: the second round.* Next, each struct and each trait has its members
looked at, the signature of each before its body and its decorators that mean
nothing after it, and then the signatures of what its traits require, with the types of the constants that these promise.
An unused constant of a function has its turn in this round, where the function
stands. The body of a default method is looked at after the signature of the method. So an error in the body of any function comes before
one in the body of any method. The members of an extension are looked at together: before those of
the struct when the extension has its turn before it, and after them otherwise.
:::

:::readable MojoGrimoire.Check.lastRound
*Rule: meeting the traits.* Whether each struct has all that its traits
require is asked after both rounds, its constants before its methods. A struct that lacks a method is therefore
reported only when no body and no signature holds an error.
:::

:::readable MojoGrimoire.Check.resolveProgram MojoGrimoire.Check.traitCycle MojoGrimoire.Check.checkDecls
*Rule: the first error.* Two structs of one name, or a struct and a function,
or a constant and any other declaration of its name, come before everything
else. The rounds follow, and after them the unused constants of methods. In a program of several files
the main file goes through all of them before the others.
:::

```pins
MojoGrimoire.Check.leastFailing 17900616034301726914

MojoGrimoire.Check.resolveBody 10329100043147394485

MojoGrimoire.Check.membersByName 3172472220519442196

MojoGrimoire.Check.memberBody 6523088169581147198

MojoGrimoire.Check.withMemberBody 9542999879577958021

MojoGrimoire.Check.firstRound 17045186979825599238

MojoGrimoire.Check.secondRound 15400105498998121456

MojoGrimoire.Check.lastRound 14890872933625116613

MojoGrimoire.Check.resolveProgram 13240232315315050046

MojoGrimoire.Check.checkDecls 2691620295294412010

MojoGrimoire.Check.resolveCheck 10284131271964943560

MojoGrimoire.Check.checkRunner 12073038807872860683

MojoGrimoire.Check.runTurns 13593833788481576225

MojoGrimoire.Check.traitCycle 8853469873068423163

MojoGrimoire.Check.resolveDefaults 13956088620340880601

MojoGrimoire.Check.neededBefore 17142247825755148073

MojoGrimoire.Check.memberParts 16214035342987461522

```
