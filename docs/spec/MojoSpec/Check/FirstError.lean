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

:::readable MojoGrimoire.Check.TypeUse MojoGrimoire.Check.repeatsParam MojoGrimoire.Check.anyRepeatsParam MojoGrimoire.Check.typeUses MojoGrimoire.Check.paramUses MojoGrimoire.Check.openUses MojoGrimoire.Check.usesIn
*Definition: the names in a type.* The names in a written type are taken from
left to right, each with the number of containers around it: `S` stands in
none in `S`, in one in `List[S]`, and in two in `List[List[S]]`. An
`Optional`, a tuple, an array and a view are containers too. A pointer is
none, since it can be copied whatever it points to, and what it points to
starts a count of its own: `S` stands in none in `List[Pointer[S, o]]`, and in
one in `Pointer[List[S], o]`. The type of a function starts a count of its own
too. A function type that repeats the name of a
parameter is an error at the repeat, so what follows it is not needed.
One whose `abi` names no conventions is an error before its names, so it gives
none.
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
its initializers. Their types are needed as in a parameter that is read, those
of the initializers first. The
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
the signature of `f`. A name that every program has in scope is never unknown,
so a use of one that this specification does not cover hides no later error.
:::

:::readable MojoGrimoire.Check.membersByName MojoGrimoire.Check.memberBody MojoGrimoire.Check.withMemberBody
The members of a struct are taken by name: all methods of one name stand at
the first of them.
:::

:::readable MojoGrimoire.Check.firstRound
*Rule: the first round.* What no use has brought forward is looked at in
rounds, each in the order of the text. In the first, a function has its
signature looked at, then its decorators that mean nothing, and then its body,
one overload after the other, and a struct its traits and what it holds. A
trait that declares a field is an error here, whatever the type of the field.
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

MojoGrimoire.Check.ResolveM 16382797732743931496

MojoGrimoire.Check.checkAt 4501748512671397671

MojoGrimoire.Check.TypeUse 17664221440608057119

MojoGrimoire.Check.typeUses 2967002381125168178

MojoGrimoire.Check.paramUses 6398127456511966792

MojoGrimoire.Check.openUses 6885997468918972977

MojoGrimoire.Check.usesIn 8189287978427916521

MojoGrimoire.Check.overloadsOf 14719557661581468782

MojoGrimoire.Check.leastDepth 10045191417037042161

MojoGrimoire.Check.resolveUses 4984051198749397815

MojoGrimoire.Check.resolveTraitsIn 10645429877837963445

MojoGrimoire.Check.resolveTraits 8560682157295934898

MojoGrimoire.Check.resolveContentsIn 11831177333700625626

MojoGrimoire.Check.resolveContents 14162497242980738882

MojoGrimoire.Check.resolveFun 8007135695679946931

MojoGrimoire.Check.resolveUsed 17820666499320447801

MojoGrimoire.Check.resolveName 628210225629094747

MojoGrimoire.Check.resolveMethod 13134953475031796479

MojoGrimoire.Check.resolveMember 17904526667768853372

MojoGrimoire.Check.resolveHeld 12543036806642651907

MojoGrimoire.Check.resolveNeed 11309307169452428682

MojoGrimoire.Check.leastFailing 17900616034301726914

MojoGrimoire.Check.resolveBody 18348172694325200538

MojoGrimoire.Check.membersByName 5635153218850128038

MojoGrimoire.Check.memberBody 6523088169581147198

MojoGrimoire.Check.withMemberBody 9542999879577958021

MojoGrimoire.Check.firstRound 15036083313847170480

MojoGrimoire.Check.secondRound 2110083675562094056

MojoGrimoire.Check.lastRound 13360612795018755042

MojoGrimoire.Check.resolveProgram 9803533604041189242

MojoGrimoire.Check.checkDecls 12070051390537531068

MojoGrimoire.Check.repeatsParam 6322035784065372361

MojoGrimoire.Check.anyRepeatsParam 8610399966025547153
```
