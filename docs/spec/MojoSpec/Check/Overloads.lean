import VersoManual
import MojoGrimoire.Check.Overloads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Overloads` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Overload resolution: readable blocks" =>

:::moduleDocs (fingerprint := "10717062667724884000")
:::

Which declaration of an overloaded name a call runs: the one that fits
its arguments best, as Mojo picks it.

:::readable MojoGrimoire.Check.ArgForm MojoGrimoire.Check.LitInfo MojoGrimoire.Check.ResArg MojoGrimoire.Check.Candidate MojoGrimoire.Check.Score MojoGrimoire.Check.Pick MojoGrimoire.Check.litConversions MojoGrimoire.Check.argConversions MojoGrimoire.Check.ResArg.untypedLiteral MojoGrimoire.Check.argMismatches MojoGrimoire.Check.passedParams MojoGrimoire.Check.boundCount MojoGrimoire.Check.scoreArgs MojoGrimoire.Check.candidateScore MojoGrimoire.Check.Score.better MojoGrimoire.Check.pickOverload MojoGrimoire.Check.overloadKind MojoGrimoire.Check.funCandidates MojoGrimoire.Check.methodCandidates (fingerprint := "7213109374247594336")

```grammar MojoGrimoire.Check.ArgForm
a
place    \mathsf{place}
value    \mathsf{value}
transfer \mathsf{transfer}
```


```grammar MojoGrimoire.Check.LitInfo
l
elem     \mathsf{elem}
len      \mathsf{len}
untyped  \mathsf{untyped}
```


```grammar MojoGrimoire.Check.ResArg
a
ty       \mathsf{ty}
form     \mathsf{form}
lit      \mathsf{lit}
```


```grammar MojoGrimoire.Check.Candidate
c
name     \mathsf{name}
fd       \mathsf{fd}
```


```grammar MojoGrimoire.Check.Score
s
conversions  \mathsf{conversions}
mismatches   \mathsf{mismatches}
bindings     \mathsf{bindings}
```


```grammar MojoGrimoire.Check.Pick
p
one        \mathsf{one}
noneFit    \mathsf{noneFit}
ambiguous  \mathsf{ambiguous}
```


*Definition: how a call fits a candidate.* An argument is a place that
may or may not change, a value, or a transfer, which passes as a value;
a list literal also knows its element type, its length, and whether it
has no type of its own. A candidate is a declaration and the name the
call names it by. An argument fits a parameter of its type; a list
literal with no type of its own fits a list of its elements' type, an
array of its length, or an $`\mathsf{Int}` when its elements are `Int`s, with
one implicit conversion; an $`\mathsf{Int}` checks the literal's length
only once it is picked, so `[1, 2]` fits both `List[Int]` and `Int`. An argument
mismatches its parameter's convention by one when it is a value used by
value, such as an $`\mathsf{Int}`, passed to a `mut`, `var` or `ref`
parameter, which takes it in memory; by one more when it is a temporary
passed to a `ref` parameter; by two when it is a place passed to a `var`
parameter, which copies it; and by one when it is a temporary not used by
value passed to a `read` parameter. A list literal with no type of its
own mismatches a `read` or `ref` parameter by one, and a `var` one not at
all. A `mut`
parameter takes only a place that may change. A candidate's score sums
its arguments' conversions and mismatches, and counts its bound
parameters, each `ref` one twice, since it binds an origin of its own:
so `mut` fits a place better than `ref`, and `read` better than both.
The candidate with the fewest conversions, then the fewest mismatches,
then the fewest bound parameters runs; none that fits is no matching
call, and a tie on the best score is ambiguous. The candidates of a call
of a free function are its declarations (`funCandidates`), and those of a
method its struct's methods of that name (`methodCandidates`), when the
program declares more than one, each under a name of its own.
`overloadKind` is the kind of a convention that tells two declarations
apart.
:::
