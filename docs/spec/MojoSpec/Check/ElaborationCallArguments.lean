import VersoManual
import MojoGrimoire.Check.ElaborationCallArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initialization of named arguments" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.read_success MojoGrimoire.Check.CallInput.called_named_arg
On a reachable flow path, passing a directly named non-alias variable requires its whole value to be readable. This requirement also applies when the parameter makes a copy or asks for mutable access.
:::

:::readable MojoGrimoire.Check.CallInput.readonly_lookup MojoGrimoire.Check.CallInput.readonly_expect MojoGrimoire.Check.CallInput.readonly_implicit MojoGrimoire.Check.CallInput.readonly_mutable
Variable lookup, type matching, implicit-copy permission and the mutability test preserve the state on success.
:::

:::readable MojoGrimoire.Check.CallInput.pass_state MojoGrimoire.Check.CallInput.arg_state
Passing an ordinary named variable records its location and the current position in the change history. Successful argument matching keeps each variable record as it was.
:::

:::readable MojoGrimoire.Check.CallInput.ordinary MojoGrimoire.Check.CallInput.marks MojoGrimoire.Check.CallInput.args_state MojoGrimoire.Check.CallInput.whole_owned
A whole argument list may name the same variable several times. Successful reachable argument matching proves every named input initialized and produces its locations in order with the current change mark. An owned one may be destroyed after its last use.
:::

```pins
MojoGrimoire.Check.CallInput.read_success 14536109744065458615

MojoGrimoire.Check.CallInput.called_named_arg 5080454226220514492

MojoGrimoire.Check.CallInput.readonly_lookup 15148238526228147751

MojoGrimoire.Check.CallInput.readonly_expect 3545863115109751538

MojoGrimoire.Check.CallInput.readonly_implicit 4044153766600373920

MojoGrimoire.Check.CallInput.readonly_mutable 17147913071740678125

MojoGrimoire.Check.CallInput.pass_state 2967767526481996903

MojoGrimoire.Check.CallInput.arg_state 1375036075120593045

MojoGrimoire.Check.CallInput.ordinary 13277687486549595721

MojoGrimoire.Check.CallInput.marks 13250064406474899665

MojoGrimoire.Check.CallInput.args_state 13473065022818053482

MojoGrimoire.Check.CallInput.whole_owned 80821992469292294
```
