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

:::readable MojoGrimoire.Check.Agrees MojoGrimoire.Check.Agrees.refl MojoGrimoire.Check.Agrees.symm MojoGrimoire.Check.Agrees.trans MojoGrimoire.Check.Agrees.fails MojoGrimoire.Check.Agrees.bind
*Definition: checks that agree.* Two checks agree when each succeeds from
exactly the states the other does, with the same result and state. They
may fail with different errors, but from the same states, and agreement
is kept by sequencing.
:::

:::readable MojoGrimoire.Check.throw_never MojoGrimoire.Check.bind_never MojoGrimoire.Check.bind_throw_fails MojoGrimoire.Check.tryCatch_agrees
*Fact: handlers that always fail.* A thrown error never succeeds, nor
does a check followed by one that never succeeds. A check whose failure is
handled by a step that never succeeds agrees with the check itself.
:::

:::readable MojoGrimoire.Check.deferMatch_agrees MojoGrimoire.Check.deferMatch?_agrees MojoGrimoire.Check.deferMatch?_none MojoGrimoire.Check.resultCopyLast_handler_fails MojoGrimoire.Check.resultArg_agrees MojoGrimoire.Check.valueArg_agrees MojoGrimoire.Check.valueArg_none
*Fact: a match that waits succeeds as the match does.* A match whose
failure waits for what comes after its argument agrees with the match,
and with nothing after it, it is the match. A value argument whose
returned reference is checked again agrees with the same argument checked
with nothing after it.
:::

:::readable MojoGrimoire.Check.passExprArg_agrees MojoGrimoire.Check.passTransferArg_agrees MojoGrimoire.Check.checkArg_agrees MojoGrimoire.Check.checkArg_alone
*Fact: arguments that wait succeed as they do alone.* Passing a value or
a transfer whose matches wait agrees with passing it with nothing after
it, and so does checking any argument: where it succeeds, it succeeds as
the same argument checked on its own.
:::

```pins
MojoGrimoire.Check.Agrees 2413516531396979584

MojoGrimoire.Check.Agrees.refl 8283731895291175040

MojoGrimoire.Check.Agrees.symm 12732174736820888182

MojoGrimoire.Check.Agrees.trans 17552384134400715170

MojoGrimoire.Check.Agrees.fails 1269423633080843203

MojoGrimoire.Check.Agrees.bind 10776635585753949466

MojoGrimoire.Check.throw_never 7820085652848741861

MojoGrimoire.Check.bind_never 18352636851939162909

MojoGrimoire.Check.bind_throw_fails 13133447533202530779

MojoGrimoire.Check.tryCatch_agrees 8323681207130799886

MojoGrimoire.Check.deferMatch_agrees 8350768169195722523

MojoGrimoire.Check.deferMatch?_agrees 6545021449107503188

MojoGrimoire.Check.deferMatch?_none 13606082135553374706

MojoGrimoire.Check.resultCopyLast_handler_fails 7054452733322805768

MojoGrimoire.Check.resultArg_agrees 13499037321010389268

MojoGrimoire.Check.valueArg_agrees 10878536444845298462

MojoGrimoire.Check.valueArg_none 905313378905089264

MojoGrimoire.Check.passExprArg_agrees 17386068421779592765

MojoGrimoire.Check.passTransferArg_agrees 12815345821649072686

MojoGrimoire.Check.checkArg_agrees 10220398255704498988

MojoGrimoire.Check.checkArg_alone 7905619167768176635
```
