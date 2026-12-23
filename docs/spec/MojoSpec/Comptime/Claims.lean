import VersoManual
import MojoGrimoire.Comptime.Claims
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What proves a claim: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Claim MojoGrimoire.Comptime.Claim.text MojoGrimoire.Comptime.Claim.texts MojoGrimoire.Comptime.joined MojoGrimoire.Comptime.Claim.opposite
*Definition: claims.* The condition after `where` is a claim, and so is each
condition that is known to hold somewhere. Claims joined by `and` or by `or`
are a set: neither their order nor a repetition matters, and `not not c` is
`c`. `not (a == b)` is `a != b`.
:::

:::readable MojoGrimoire.Comptime.comparisonClaim MojoGrimoire.Comptime.claimOf
*Definition: the claim of a condition.* A comparison is between normal
forms. `n > k` for a known `k` is `n >= k + 1`, and `n < k` is `n <= k - 1`.
`a > b` is `b < a`, and `b == True` is `b`. A condition with a known normal form
is $`\mathsf{true}` or $`\mathsf{false}`.
:::

:::readable MojoGrimoire.Comptime.knownClaims MojoGrimoire.Comptime.equals MojoGrimoire.Comptime.equal? MojoGrimoire.Comptime.contradict MojoGrimoire.Comptime.Claim.isJoined MojoGrimoire.Comptime.Claim.value? MojoGrimoire.Comptime.proved?
*Rule: proof.* Proving is comparing. Where the claims $`K` are known, a
claim holds when it is in $`K`, or is a part of an `and` in $`K`. `a and b`
holds when both do, and `a or b` when one does. `a == b` holds when the
equalities in $`K` lead from one to the other. A claim is false when its
opposite is in $`K`, or when its parts make it so, as is `n == 1` where
`n == 0` is known. The opposite of an `and` or an `or` is proved only by an
equal claim, and is never false. Where the claims in $`K` contradict one
another, such as `n == 0` and `n == 2`, every claim holds. There is no
arithmetic: `n > 2` does not prove `n > 1`. A claim that is false is
`violatedConstraint`, and one that is neither proved nor false is
`unprovenConstraint`.
:::

:::readable MojoGrimoire.Comptime.Claim.otherwise MojoGrimoire.Comptime.Claim.holdsAny MojoGrimoire.Comptime.deniedParts
*Rule: denied claims.* In the `else` branch of a condition its opposite is
known, unless the condition is an `and` or an `or`, or `not` of one. Such a
condition is only denied: it is false there, but that does not prove its
opposite. When an `or` is denied, so is each of its parts. When an `and` is
denied and all its parts but one are true, the last is taken for the whole
condition; an `and` that holds an `or` tells nothing before that. A denied `b`
proves `not b`, a denied `a == b` proves `a != b`, and a denied `not (n > 0)`
proves `n > 0`. No other denied claim proves its opposite.
:::

```pins

MojoGrimoire.Comptime.Claim 6770418099799983378

MojoGrimoire.Comptime.Claim.text 17215805242569158423

MojoGrimoire.Comptime.Claim.texts 6519380621413909167

MojoGrimoire.Comptime.joined 2949692445189161576

MojoGrimoire.Comptime.Claim.opposite 14700001061507073050

MojoGrimoire.Comptime.comparisonClaim 3046147231125604593

MojoGrimoire.Comptime.claimOf 1570235597864833668

MojoGrimoire.Comptime.knownClaims 14810191380247513784

MojoGrimoire.Comptime.contradict 6294428140532117666

MojoGrimoire.Comptime.Claim.isJoined 2431979764085700879

MojoGrimoire.Comptime.Claim.otherwise 9741129405960024808

MojoGrimoire.Comptime.Claim.value? 3915067841498454944

MojoGrimoire.Comptime.proved? 15213225596089103638

MojoGrimoire.Comptime.equals 10858073331088131072

MojoGrimoire.Comptime.equal? 22787216854977626

MojoGrimoire.Comptime.Claim.holdsAny 12630316843462947402

MojoGrimoire.Comptime.deniedParts 1391964877959879148
```
