import VersoManual
import MojoGrimoire.Comptime.ClaimedViews
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Where a claim ends: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.noteWhole MojoGrimoire.Comptime.grantsOf MojoGrimoire.Comptime.viewedStruct MojoGrimoire.Comptime.ClaimedView MojoGrimoire.Comptime.ClaimedView.of MojoGrimoire.Comptime.ClaimedView.state MojoGrimoire.Comptime.claimedViews
*Rule: what a claim gives ends with the claim.* A claim of a `where` holds in the
declaration that has it, one of a `comptime if` in its branch, and one of a
`comptime assert` from there to the end of its block. In these places a type has all that the
claim gives it. Before, after, in the `else` and in other methods it has what it had:
```
def twice[T: Movable & Deinitable](x: T):
    comptime if conforms_to(T, Copyable):
        var a = x.copy()
    var b = x.copy()  # notCopyable: the claim has ended
```
A program is valid when each part of it is valid with the claims that hold there.
:::

:::readable MojoGrimoire.Comptime.claimsMark MojoGrimoire.Comptime.claimsMark? MojoGrimoire.Comptime.markClaims MojoGrimoire.Comptime.viewedStmt MojoGrimoire.Comptime.hasMarkStmt MojoGrimoire.Comptime.hasMark
*Definition: the part of a block where a claim holds.* It goes from where the claim is made
to the end of the block, with the blocks inside it. Where the other parts of the program are
checked, it stands for code that never ends.
:::

```pins

MojoGrimoire.Comptime.markClaims 6459724115238415449

MojoGrimoire.Comptime.noteWhole 14133642999093072968

MojoGrimoire.Comptime.grantsOf 10267432341977346541

MojoGrimoire.Comptime.viewedStruct 15298970507908526325

MojoGrimoire.Comptime.ClaimedView 18291641721792201844

MojoGrimoire.Comptime.claimedViews 14956556053935054474

MojoGrimoire.Comptime.ClaimedView.of 9002865953261748517

MojoGrimoire.Comptime.ClaimedView.state 13827356469692738662

MojoGrimoire.Comptime.claimsMark 9467166318933233539

MojoGrimoire.Comptime.claimsMark? 10657554763364231814

MojoGrimoire.Comptime.viewedStmt 13411644511518433834

MojoGrimoire.Comptime.hasMarkStmt 15641665657997023906

MojoGrimoire.Comptime.hasMark 9078998437145466841
```
