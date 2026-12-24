import VersoManual
import MojoGrimoire.Parse.StructMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.StructMembers`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Traits and members of a struct: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.traitComposition MojoGrimoire.Parse.conformances
*Definition: the traits of a head.* A composition joins traits by `&`, and
parentheses may group a part of it. Each trait is recorded once, in the order
written. A conformance is a composition, with the condition after its `where`,
if it has one. `not K` stands for `K where False`.
:::

:::readable MojoGrimoire.Parse.PState.deinitScope MojoGrimoire.Parse.memberEnd MojoGrimoire.Parse.memberDocstring MojoGrimoire.Parse.simpleMember MojoGrimoire.Parse.lineMembers
*Definition: members on one line.* Fields and `pass` share a line when `;`
separates them, and a `;` may end it. A string literal alone on the line after a
field or a case is the docstring of that member, when no `;` ends the member.
The destructor has `self` alone as its parameter.
:::

```pins
MojoGrimoire.Parse.traitComposition 8742463182203813731

MojoGrimoire.Parse.conformances 5043660829022961691

MojoGrimoire.Parse.PState.deinitScope 3358394852613628601

MojoGrimoire.Parse.memberEnd 14135602671412604530

MojoGrimoire.Parse.memberDocstring 5489863560108077644

MojoGrimoire.Parse.simpleMember 7297442770444577542

MojoGrimoire.Parse.lineMembers 12774654031615810044
```
