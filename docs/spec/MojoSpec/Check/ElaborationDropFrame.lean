import VersoManual
import MojoGrimoire.Check.ElaborationDropFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The frame of the second-pass induction" =>

:::moduleDocs
:::

The second pass of the explicit form wraps operations in releases and adds no binding. A source check of an expression runs in one state, and the check of a wrapping of it in another, which has the same shape, is quiet and outside instantiation, and can destroy every place that a wrapper releases. The wrapped check follows the source check when whatever the source gives, the wrapped one gives too, in a state of the same shape that keeps the bindings, the reachability, the phase and the setting of every check of the state it started from.

:::readable MojoGrimoire.Check.TypeCleanup.Same.symm MojoGrimoire.Check.TypeCleanup.Same.across
Two states of the same shape are so either way round, and stay so when each takes a step that keeps its own shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Frame MojoGrimoire.Check.TypeCleanup.Frame.refl MojoGrimoire.Check.TypeCleanup.Frame.trans MojoGrimoire.Check.TypeCleanup.Same.frame MojoGrimoire.Check.TypeCleanup.Frame.silent MojoGrimoire.Check.TypeCleanup.Frame.phase MojoGrimoire.Check.TypeCleanup.Frame.extends
*Definition: the frame of a state.* A state keeps the frame of another when its bindings have the same names, declared types and access modes, position by position, and it has the same reachability, phase and setting of every check. Keeping the frame is reflexive and transitive, follows from having the same shape, and keeps a state quiet, outside instantiation, and every visible declaration.
:::

:::readable MojoGrimoire.Check.TypeCleanup.releasesIn MojoGrimoire.Check.TypeCleanup.releasesPlace MojoGrimoire.Check.TypeCleanup.releasesList MojoGrimoire.Check.TypeCleanup.releases_withDropsOf
*Definition: the places a wrapping releases.* The places that the wrappers of an expression release are those of each wrapper, before its call, early after it and after it, and those of its operands and of the indices of its places. Wrapping an operation adds its own releases in front of its operation's.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Start MojoGrimoire.Check.TypeCleanup.Start.next MojoGrimoire.Check.TypeCleanup.Start.sub
*Definition: a start.* A state is a start of the check of a wrapping, against the state of the source check, when the two have the same shape, it is quiet and outside instantiation, and every place in a given list is destructible in it. A start carries over to any later pair of states of the same shape whose second keeps its frame, and to any part of the list.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Follows MojoGrimoire.Check.TypeCleanup.Follows.bind MojoGrimoire.Check.TypeCleanup.Follows.pure MojoGrimoire.Check.TypeCleanup.Follows.keeps MojoGrimoire.Check.TypeCleanup.Follows.reads
*Definition: following a check.* A check follows another from two states when, whenever the other succeeds from the first state, it succeeds from the second with a related value, in a state of the same shape as the other's that keeps the frame of the second. Following composes along a sequence of checks. Returning related values follows; so do two checks that each keep the shape of their own state and give the same value, and in particular two reads.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Wraps.strip MojoGrimoire.Check.TypeCleanup.WrapsInner.strip MojoGrimoire.Check.TypeCleanup.WrapsList.strip MojoGrimoire.Check.TypeCleanup.WrapsPlace.strip
A wrapping, an inner operand, a list of operands and a place are what they wrap once every release and every filled cell in them is erased.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Same.symm 8071018219833025066

MojoGrimoire.Check.TypeCleanup.Same.across 9759172139936908509

MojoGrimoire.Check.TypeCleanup.Frame 12768113126956135770

MojoGrimoire.Check.TypeCleanup.Frame.refl 7670570020418081354

MojoGrimoire.Check.TypeCleanup.Frame.trans 13612591575217796242

MojoGrimoire.Check.TypeCleanup.Same.frame 14929105605941436427

MojoGrimoire.Check.TypeCleanup.Frame.silent 13440877164309324137

MojoGrimoire.Check.TypeCleanup.Frame.phase 9217085751475089068

MojoGrimoire.Check.TypeCleanup.Frame.extends 14534949115695740351

MojoGrimoire.Check.TypeCleanup.releasesIn 13091648906708312658

MojoGrimoire.Check.TypeCleanup.releasesPlace 11646292615007439175

MojoGrimoire.Check.TypeCleanup.releasesList 8075384869403454361

MojoGrimoire.Check.TypeCleanup.releases_withDropsOf 6604108255975742634

MojoGrimoire.Check.TypeCleanup.Start 14107936250821516801

MojoGrimoire.Check.TypeCleanup.Start.next 3875310493554877918

MojoGrimoire.Check.TypeCleanup.Start.sub 13480305519701842196

MojoGrimoire.Check.TypeCleanup.Follows 12343573325074679222

MojoGrimoire.Check.TypeCleanup.Follows.bind 10538871733168669586

MojoGrimoire.Check.TypeCleanup.Follows.pure 1854194198104845017

MojoGrimoire.Check.TypeCleanup.Follows.keeps 5957685520910389183

MojoGrimoire.Check.TypeCleanup.Follows.reads 1859246708598395239

MojoGrimoire.Check.TypeCleanup.Wraps.strip 13974209608020754320

MojoGrimoire.Check.TypeCleanup.WrapsInner.strip 14242484168180253074

MojoGrimoire.Check.TypeCleanup.WrapsList.strip 8732688065383865146

MojoGrimoire.Check.TypeCleanup.WrapsPlace.strip 3040495785818172187
```
