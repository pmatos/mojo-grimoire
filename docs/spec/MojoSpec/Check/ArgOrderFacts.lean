import VersoManual
import MojoGrimoire.Check.ArgOrderFacts
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of a call's errors accepts the same programs" =>

:::moduleDocs
:::

The order in which a call reports its errors changes only which error a
rejected call reports: every check that waits succeeds exactly where the
same check without waiting does, with the same result and state.

:::readable MojoGrimoire.Check.CopiesRef MojoGrimoire.Check.methodRef_true MojoGrimoire.Check.throughGetter_unindexed MojoGrimoire.Check.indicesOf_unindexed MojoGrimoire.Check.checkIndices_unindexed MojoGrimoire.Check.methodCall_false MojoGrimoire.Check.checkExprAs_copiesRef
*Fact: a returned reference, taken as a value, is copied.* A call of a
function, or of a method on a place that holds no index, whose signature
says it returns a reference that stays live, succeeds as a value exactly where it
succeeds by reference and the copy of its result then succeeds. A place
that holds no index has no index to check.
:::

:::readable MojoGrimoire.Check.resultArg_agrees MojoGrimoire.Check.valueArg_agrees
*Fact: a value argument that waits succeeds as it does alone.* A match
whose failure waits agrees with the match, and so does a literal
argument's. A value argument whose returned reference is copied as part of
its match agrees with the same argument checked with nothing after it,
when checking a call that returns a reference as a value is checking it by
reference and then copying its result.
:::

:::readable MojoGrimoire.Check.passExprArg_agrees MojoGrimoire.Check.passTransferArg_agrees MojoGrimoire.Check.checkArg_agrees MojoGrimoire.Check.checkArg_alone
*Fact: arguments that wait succeed as they do alone.* Passing a value or
a transfer whose matches wait agrees with passing it with nothing after
it, and so does checking any argument: where it succeeds, it succeeds as
the same argument checked on its own.
:::

```pins
MojoGrimoire.Check.resultArg_agrees 11298622904342755401

MojoGrimoire.Check.valueArg_agrees 13326567499141825026

MojoGrimoire.Check.passExprArg_agrees 3213610855785096377

MojoGrimoire.Check.passTransferArg_agrees 3275739235169353809

MojoGrimoire.Check.checkArg_agrees 15976834899812966611

MojoGrimoire.Check.checkArg_alone 7905619167768176635

MojoGrimoire.Check.CopiesRef 4294216302918555172

MojoGrimoire.Check.methodRef_true 2315882324208739561

MojoGrimoire.Check.throughGetter_unindexed 561835954325445750

MojoGrimoire.Check.indicesOf_unindexed 3771901588634867334

MojoGrimoire.Check.checkIndices_unindexed 10634179782737573602

MojoGrimoire.Check.methodCall_false 1757595963128517441

MojoGrimoire.Check.checkExprAs_copiesRef 14420315089509222791
```
