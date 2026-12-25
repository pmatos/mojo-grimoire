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

:::readable MojoGrimoire.Parse.traitComposition MojoGrimoire.Parse.entryMessageText MojoGrimoire.Parse.traitEntry MojoGrimoire.Parse.writtenEntry MojoGrimoire.Parse.conformances
*Definition: the list of traits.*

$$`\begin{array}{lcl}
\mathit{traits} & ::= & (\,) \mid (\mathit{entry}~(,~\mathit{entry})^*~,^?) \\
\mathit{entry} & ::= & \mathit{composition}~(\mathsf{where}~e)^? \mid \mathsf{not}~\mathit{composition}~(\mathsf{else}~e)^? \\
\mathit{composition} & ::= & \mathit{trait}~(\mathbin{\&}~\mathit{trait})^* \\
\mathit{trait} & ::= & \mathit{name} \mid \mathit{ftype} \mid (\mathit{composition})
\end{array}`

The struct has the traits before `where` only when the condition after it holds.
An entry after `not` is a trait that the struct opts out of, with the message
of the errors about it. An unknown trait name fails resolution. Empty
parentheses after the name declare no conformances. Each entry in the comma list
may join names with `&`, and the list may end with a comma. For example,
`S((Movable & Copyable),)` declares the same traits in the same order as
`S(Movable, Copyable)`. An entry that no list may hold, such as one with `not`
twice, a type with arguments or a value, is kept, and is an error once the traits are checked.
:::

:::readable MojoGrimoire.Parse.operatorEntry? MojoGrimoire.Parse.structConformances
*Definition: an entry with an operator.* An entry may also be written as an expression with
operators, such as `Copyable & Int` or `Int + 1`. The parameters of the struct are operands there
like types. When `&` joins only names that may all be traits, the entry is a composition.
:::

:::readable MojoGrimoire.Parse.PState.deinitScope MojoGrimoire.Parse.memberEnd MojoGrimoire.Parse.memberDocstring MojoGrimoire.Parse.simpleMember MojoGrimoire.Parse.lineMembers
*Definition: members on one line.* Fields and `pass` share a line when `;`
separates them, and a `;` may end it. A string literal alone on the line after a
field or a case is the docstring of that member, when no `;` ends the member.
The destructor has `self` alone as its parameter.
:::

```pins
MojoGrimoire.Parse.traitComposition 8742463182203813731

MojoGrimoire.Parse.conformances 5995244892291312655

MojoGrimoire.Parse.entryMessageText 5834612594361004107

MojoGrimoire.Parse.traitEntry 5374399319071390944

MojoGrimoire.Parse.PState.deinitScope 3358394852613628601

MojoGrimoire.Parse.memberEnd 14135602671412604530

MojoGrimoire.Parse.memberDocstring 5489863560108077644

MojoGrimoire.Parse.simpleMember 1712152165665616025

MojoGrimoire.Parse.lineMembers 12774654031615810044

MojoGrimoire.Parse.writtenEntry 17986492243746533769

MojoGrimoire.Parse.operatorEntry? 16636533091752992212

MojoGrimoire.Parse.structConformances 12354003405569198296
```
