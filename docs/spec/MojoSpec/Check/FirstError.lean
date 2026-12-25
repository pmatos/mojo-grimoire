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

:::readable MojoGrimoire.Check.Turn MojoGrimoire.Check.Site MojoGrimoire.Check.defaultPart MojoGrimoire.Check.Checks MojoGrimoire.Check.CheckRunner
*Definition: the checks of compile-time code.* The check of a constant, of a
claim or of a default value is a function of its own that nothing in the text
of the program calls. A use of the constant calls it. A check that no use has
brought forward has a turn: before all else, for a name that the file declares
twice; in the first round, with its trait or a struct that has the trait, for a
name that a trait declares twice, at least once for a constant, and at its
place in the file for the rest; with the members of its struct;
after the bodies, for an unused constant of a function; or when the
struct's traits are looked at.
:::

:::readable MojoGrimoire.Check.Resolved MojoGrimoire.Check.ResolveM MojoGrimoire.Check.checkAt
What has been looked at once is not looked at again. A function whose
signature is being looked at is marked, so that a signature that needs itself
is found. A trait is marked in the same way.
:::

:::readable MojoGrimoire.Check.runCheck MojoGrimoire.Check.runNeeded
A signature needs the constants that its types and its default values name,
one parameter after the other: in `def f(a: T, b: Array[Int, N])` an unknown
`T` comes before an error in the value of `N`. The fields of a struct need
theirs in the same way. A check that a constant needs runs inside the check of
that constant, so the error of the innermost one is the first.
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
it is rejected. A name that no declaration gives is an error where it is
written (`nameError`).
:::

:::readable MojoGrimoire.Check.resolveTraitsIn MojoGrimoire.Check.resolveTraits
*Rule: naming a struct.* The name of a struct needs the traits that it
declares, and those that they inherit. So `def f(s: S)` reports an unknown
trait of `S`, but not an unknown type of one of its fields. A trait that
inherits from itself, through any number of others, is a cycle, and so is a
struct that names itself among its traits, `struct S(S)`.
:::

:::readable MojoGrimoire.Check.namesUnknown MojoGrimoire.Check.repaired MojoGrimoire.Check.resolvePart MojoGrimoire.Check.resolveParts MojoGrimoire.Check.resolveContentsIn MojoGrimoire.Check.resolveContents
*Rule: what a struct holds.* Beyond its traits, a struct holds its fields and
its initializers. Their types are needed as in a parameter that is read, those
of the initializers first. A struct in a list, as `S` in a field of the type
`List[S]`, comes after the last field, and is needed in the same way. Only what a list of
lists holds comes before the types of the next fields. The
parts of a struct may use the struct itself.
:::

:::readable MojoGrimoire.Check.resolveFun MojoGrimoire.Check.resolveUsed MojoGrimoire.Check.resolveName
*Rule: using a function.* A use of a function needs the signatures of all
functions of that name, whichever one it calls, and rejects two of the same
signature. A signature takes its parameters in order, then its result, and then the
origins that it names, so an error in the origin of a function comes before one in a
method of any struct, also of a struct declared earlier. When
a signature needs itself, as in `def f(a: f)`, it is a cycle, reported at
the function that is entered for the second time.
:::

:::readable MojoGrimoire.Check.resolveMethodIn MojoGrimoire.Check.resolveMethod MojoGrimoire.Check.resolveMember
*Rule: using a member.* A use of a member needs what the struct holds, and
then the signatures of all methods of that name. Another member of the
struct is not needed, so its errors come later. A type in a signature that
applies a getter of an earlier parameter needs the signature of that getter first,
and two getters whose signatures need each other are rejected as recursive.
:::

:::readable MojoGrimoire.Check.resolveHeld MojoGrimoire.Check.resolveNeed
Each need of a statement is met in one of these ways.
:::

:::readable MojoGrimoire.Check.traitsPart MojoGrimoire.Check.wherePart
*Definition: the parts with conditions.* The conditions on the traits of a struct, and the
`where` of each of its methods, are parts of the struct like its fields. Whether a type
meets such a condition is asked of the whole type, so the part needs what the struct of
that type holds.
:::

```pins
MojoGrimoire.Check.Resolved 2583652636832927300

MojoGrimoire.Check.ResolveM 533335803884214606

MojoGrimoire.Check.checkAt 4501748512671397671

MojoGrimoire.Check.TypeUse 17664221440608057119

MojoGrimoire.Check.typeUses 7565327575878630517

MojoGrimoire.Check.paramUses 6398127456511966792

MojoGrimoire.Check.openUses 6885997468918972977

MojoGrimoire.Check.usesIn 8189287978427916521

MojoGrimoire.Check.overloadsOf 9257732507489863685

MojoGrimoire.Check.leastDepth 10045191417037042161

MojoGrimoire.Check.resolveUses 6266827085103445394

MojoGrimoire.Check.resolveTraitsIn 143055442406775112

MojoGrimoire.Check.resolveTraits 8560682157295934898

MojoGrimoire.Check.resolveContentsIn 4216483239768553298

MojoGrimoire.Check.resolveContents 14162497242980738882

MojoGrimoire.Check.resolveFun 8393790513645922785


MojoGrimoire.Check.resolveUsed 17820666499320447801

MojoGrimoire.Check.resolveName 2273293460154157130

MojoGrimoire.Check.resolveMethod 8589012571667381308


MojoGrimoire.Check.resolveMember 17904526667768853372

MojoGrimoire.Check.resolveHeld 12543036806642651907

MojoGrimoire.Check.resolveNeed 11309307169452428682

MojoGrimoire.Check.repeatsParam 6322035784065372361

MojoGrimoire.Check.anyRepeatsParam 8610399966025547153

MojoGrimoire.Check.Turn 9796744951750374366

MojoGrimoire.Check.Checks 686763451326476099

MojoGrimoire.Check.CheckRunner 6427455166846837288

MojoGrimoire.Check.runCheck 13821843982304612204

MojoGrimoire.Check.runNeeded 5616042154830218887

MojoGrimoire.Check.Site 6812137014686764686

MojoGrimoire.Check.defaultPart 16856918516148023016

MojoGrimoire.Check.namesUnknown 2858385680246062841

MojoGrimoire.Check.repaired 5895620523967736669

MojoGrimoire.Check.resolveParts 17468455914488501182

MojoGrimoire.Check.resolvePart 12937400349043706774

MojoGrimoire.Check.resolveMethodIn 13682650187255321678

MojoGrimoire.Check.traitsPart 10403935057673324871

MojoGrimoire.Check.wherePart 5501735093001440511
```
