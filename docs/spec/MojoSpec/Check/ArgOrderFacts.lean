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

:::readable MojoGrimoire.Check.SameOk MojoGrimoire.Check.SameOk.refl MojoGrimoire.Check.SameOk.symm MojoGrimoire.Check.SameOk.trans MojoGrimoire.Check.SameOk.fails MojoGrimoire.Check.SameOk.bind
*Definition: checks that agree.* Two checks agree when each succeeds from
exactly the states the other does, with the same result and state. They
may fail with different errors, but from the same states, and agreement
is kept by sequencing.
:::

:::readable MojoGrimoire.Check.throw_never MojoGrimoire.Check.bind_never MojoGrimoire.Check.tryCatch_agrees
*Fact: handlers that always fail.* A thrown error never succeeds, nor
does a check followed by one that never succeeds. A check whose failure is
handled by a step that never succeeds agrees with the check itself.
:::

:::readable MojoGrimoire.Check.deferMatch_agrees MojoGrimoire.Check.deferMatch?_agrees MojoGrimoire.Check.deferList?_agrees MojoGrimoire.Check.resultCopyLast_handler_fails MojoGrimoire.Check.resultArg_agrees MojoGrimoire.Check.valueArg_agrees
*Fact: a match that waits succeeds as the match does.* A match whose
failure waits for what comes after its argument agrees with the match, and
so does a literal argument's. A
value argument whose returned reference is copied as part of its match
agrees with the same argument checked with nothing after it, when checking
a call that returns a reference as a value is checking it by reference and
then copying its result.
:::

:::readable MojoGrimoire.Check.bind_at MojoGrimoire.Check.run_bind_ok MojoGrimoire.Check.requireImplicitCopy_run MojoGrimoire.Check.expectArg_run MojoGrimoire.Check.instCall_keeps MojoGrimoire.Check.copy_commutes MojoGrimoire.Check.expect_commutes
*Fact: the copy of a result moves.* The copy of a value commutes with the
misfit of its type, and with the record of an instantiated body, which
keeps whether copies are checked: in either order, the steps succeed from
the same states with the same result and state.
:::

:::readable MojoGrimoire.Check.CopiesRef MojoGrimoire.Check.methodRef_true MojoGrimoire.Check.throughGetter_unindexed MojoGrimoire.Check.indicesOf_unindexed MojoGrimoire.Check.checkIndices_unindexed MojoGrimoire.Check.methodCall_false MojoGrimoire.Check.checkExprAs_copiesRef
*Fact: a returned reference, taken as a value, is copied.* A call of a
function, or of a method on a place that holds no index, whose signature
says it returns a reference that stays live, succeeds as a value exactly where it
succeeds by reference and the copy of its result then succeeds. A place
that holds no index has no index to check.
:::

:::readable MojoGrimoire.Check.passExprArg_agrees MojoGrimoire.Check.passTransferArg_agrees MojoGrimoire.Check.checkArg_agrees MojoGrimoire.Check.checkArg_alone
*Fact: arguments that wait succeed as they do alone.* Passing a value or
a transfer whose matches wait agrees with passing it with nothing after
it, and so does checking any argument: where it succeeds, it succeeds as
the same argument checked on its own.
:::

```pins
MojoGrimoire.Check.SameOk 2413516531396979584

MojoGrimoire.Check.SameOk.refl 16643600778431454966

MojoGrimoire.Check.SameOk.symm 7673826641365513478

MojoGrimoire.Check.SameOk.trans 5219882998362426899

MojoGrimoire.Check.SameOk.fails 18415077958702443432

MojoGrimoire.Check.SameOk.bind 10311329402987896991

MojoGrimoire.Check.throw_never 7820085652848741861

MojoGrimoire.Check.bind_never 18352636851939162909

MojoGrimoire.Check.tryCatch_agrees 1877805487293540461

MojoGrimoire.Check.deferMatch_agrees 13144087842081167064

MojoGrimoire.Check.deferMatch?_agrees 11330337943239777351

MojoGrimoire.Check.deferList?_agrees 15585322017775542256

MojoGrimoire.Check.resultCopyLast_handler_fails 7054452733322805768

MojoGrimoire.Check.resultArg_agrees 11298622904342755401

MojoGrimoire.Check.valueArg_agrees 13326567499141825026

MojoGrimoire.Check.passExprArg_agrees 3213610855785096377

MojoGrimoire.Check.passTransferArg_agrees 3275739235169353809

MojoGrimoire.Check.checkArg_agrees 15976834899812966611

MojoGrimoire.Check.checkArg_alone 7905619167768176635

MojoGrimoire.Check.bind_at 18302593546220546886

MojoGrimoire.Check.run_bind_ok 11334655226649097237

MojoGrimoire.Check.requireImplicitCopy_run 13181957313741847202

MojoGrimoire.Check.expectArg_run 16160337687511523911

MojoGrimoire.Check.instCall_keeps 1648758695747546274

MojoGrimoire.Check.copy_commutes 7104401453420514283

MojoGrimoire.Check.expect_commutes 10655280040440352080

MojoGrimoire.Check.CopiesRef 4294216302918555172

MojoGrimoire.Check.methodRef_true 2315882324208739561

MojoGrimoire.Check.throughGetter_unindexed 561835954325445750

MojoGrimoire.Check.indicesOf_unindexed 3771901588634867334

MojoGrimoire.Check.checkIndices_unindexed 10634179782737573602

MojoGrimoire.Check.methodCall_false 1757595963128517441

MojoGrimoire.Check.checkExprAs_copiesRef 14420315089509222791
```
