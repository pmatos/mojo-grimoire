import VersoManual
import MojoGrimoire.Check.FirstError
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.FirstError`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The first error: readable blocks" =>

:::moduleDocs
:::

The order in which declarations are looked at decides only which error of a
program with several is reported. Whether a program is accepted does not
depend on it.

:::readable MojoGrimoire.Check.Resolved MojoGrimoire.Check.ResolveM MojoGrimoire.Check.checkAt
What has been looked at once is not looked at again. A function whose
signature is being looked at is marked, so that a signature that needs itself
is found.
:::

:::readable MojoGrimoire.Check.TypeUse MojoGrimoire.Check.typeUses MojoGrimoire.Check.paramUses MojoGrimoire.Check.openUses MojoGrimoire.Check.usesIn
*Definition: the names in a type.* The names in a written type are taken from
left to right, each with the number of containers around it: `S` stands in
none in `S`, in one in `List[S]`, and in two in `List[List[S]]`. An
`Optional`, a tuple, an array and a view are containers too. The type of a
function starts a count of its own.
:::

:::readable MojoGrimoire.Check.overloadsOf MojoGrimoire.Check.leastDepth MojoGrimoire.Check.resolveUses
*Rule: what a written type needs.* A struct in a type needs its traits. What
it holds is needed as well when a container holds it, since whether a
`List[S]` can be copied or moved depends on `S`. One container is enough in a
parameter that is only read, in a result, in a field and in the type of a
function. Two are needed in `var s: List[S]` in a body and in a parameter
that is `mut`, `ref`, `out` or `var`. A `deinit` parameter that is no
receiver is an error before any container counts, and so before the
parameters after it. A function named where a type stands needs its signatures before
it is rejected.
:::

:::readable MojoGrimoire.Check.resolveTraitsIn MojoGrimoire.Check.resolveTraits
*Rule: naming a struct.* The name of a struct needs the traits that it
declares, and those that they inherit. So `def f(s: S)` reports an unknown
trait of `S`, but not an unknown type of one of its fields.
:::

:::readable MojoGrimoire.Check.resolveContentsIn MojoGrimoire.Check.resolveContents
*Rule: what a struct holds.* Beyond its traits, a struct holds its fields and
its initializers. Their types are needed as in a parameter that is read. The
parts of a struct may use the struct itself.
:::

:::readable MojoGrimoire.Check.resolveFun MojoGrimoire.Check.resolveUsed MojoGrimoire.Check.resolveName
*Rule: using a function.* A use of a function needs the signatures of all
functions of that name, whichever one it calls, and rejects two of the same
signature. A signature takes its parameters in order and then its result. When
a signature needs itself, as in `def f(a: f)`, it is a cycle, reported at
the function that is entered for the second time.
:::

:::readable MojoGrimoire.Check.resolveMethod MojoGrimoire.Check.resolveMember
*Rule: using a member.* A use of a member needs what the struct holds, and
then the signatures of all methods of that name. Another member of the
struct is not needed, so its errors come later.
:::

:::readable MojoGrimoire.Check.resolveHeld MojoGrimoire.Check.resolveNeed
Each need of a statement is met in one of these ways.
:::

:::readable MojoGrimoire.Check.leastFailing MojoGrimoire.Check.resolveBody
*Rule: a body.* The statements of a body are taken in the order of the text.
Each has what it needs looked at first, and then its own error. An unknown
name has its place among the needs of its statement, so in `f(zz, g(1))` the
unknown `zz` comes before an error in the signature of `g`, and after one in
the signature of `f`.
:::

:::readable MojoGrimoire.Check.membersByName MojoGrimoire.Check.memberBody MojoGrimoire.Check.withMemberBody
The members of a struct are taken by name: all methods of one name stand at
the first of them.
:::

:::readable MojoGrimoire.Check.firstRound
*Rule: the first round.* What no use has brought forward is looked at in
rounds, each in the order of the text. In the first, a function has its
signature looked at and then its body, one overload after the other, and a
struct its traits and what it holds.
:::

:::readable MojoGrimoire.Check.secondRound
*Rule: the second round.* Next, each struct and each trait has its members
looked at, the signature of each before its body, and then the signatures of
what its traits require. So an error in the body of any function comes before
one in the body of any method.
:::

:::readable MojoGrimoire.Check.lastRound
*Rule: meeting the traits.* Whether each struct has all that its traits
require is asked after both rounds. A struct that lacks a method is therefore
reported only when no body and no signature holds an error.
:::

:::readable MojoGrimoire.Check.resolveProgram MojoGrimoire.Check.checkDecls
*Rule: the first error.* Two structs of one name, or a struct and a function,
come before everything else. The rounds follow. In a program of several files
the main file goes through all of them before the others.
:::

```pins

MojoGrimoire.Check.Resolved 1224405307311369609

MojoGrimoire.Check.ResolveM 15981956442578833872

MojoGrimoire.Check.checkAt 16809776007841066921

MojoGrimoire.Check.TypeUse 17664221440608057119

MojoGrimoire.Check.typeUses 2405174785411734443

MojoGrimoire.Check.paramUses 2523706815380014341

MojoGrimoire.Check.openUses 13105083517929368195

MojoGrimoire.Check.usesIn 16233324682842042719

MojoGrimoire.Check.overloadsOf 12069578259516330993

MojoGrimoire.Check.leastDepth 2756390234100689860

MojoGrimoire.Check.resolveUses 2862462128080370748

MojoGrimoire.Check.resolveTraitsIn 8822794890414471391

MojoGrimoire.Check.resolveTraits 7499178968250850115

MojoGrimoire.Check.resolveContentsIn 3651492735462114588

MojoGrimoire.Check.resolveContents 155930413799086831

MojoGrimoire.Check.resolveFun 16492913182721318602

MojoGrimoire.Check.resolveUsed 421975580817845217

MojoGrimoire.Check.resolveName 7568498085903201506

MojoGrimoire.Check.resolveMethod 10127254569105531592

MojoGrimoire.Check.resolveMember 1184062473872209477

MojoGrimoire.Check.resolveHeld 16741594984396042547

MojoGrimoire.Check.resolveNeed 14414097955271338923

MojoGrimoire.Check.leastFailing 8156380381598112483

MojoGrimoire.Check.resolveBody 13013327479651631844

MojoGrimoire.Check.membersByName 17073044896958535902

MojoGrimoire.Check.memberBody 2072484991491030483

MojoGrimoire.Check.withMemberBody 9714967731269118705

MojoGrimoire.Check.firstRound 261583940515902952

MojoGrimoire.Check.secondRound 6546119387932996964

MojoGrimoire.Check.lastRound 3626581433270667792

MojoGrimoire.Check.resolveProgram 14370869855978058148

MojoGrimoire.Check.checkDecls 6316401599242924425
```
