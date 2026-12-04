import VersoManual
import MojoGrimoire.Check.ElaborationCallArguments
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initialization of named arguments" =>

:::moduleDocs (fingerprint := "10630168809473069370")
:::

:::readable MojoGrimoire.Check.CallInput.read_success MojoGrimoire.Check.CallInput.called_named_arg (fingerprint := "11171597217932223276")
On a reachable flow path, passing a directly named non-alias variable requires its whole value to be readable. This requirement also applies when the parameter makes a copy or asks for mutable access.
:::

:::readable MojoGrimoire.Check.CallInput.readonly_lookup MojoGrimoire.Check.CallInput.readonly_expect MojoGrimoire.Check.CallInput.readonly_implicit MojoGrimoire.Check.CallInput.readonly_mutable (fingerprint := "9209168278775132787")
Variable lookup, type matching, implicit-copy permission and the mutability test preserve the state on success.
:::

:::readable MojoGrimoire.Check.CallInput.pass_state MojoGrimoire.Check.CallInput.arg_state (fingerprint := "9158771052439736901")
Passing an ordinary named variable records its location and the current position in the change history. Successful argument matching keeps each variable record as it was.
:::

:::readable MojoGrimoire.Check.CallInput.ordinary MojoGrimoire.Check.CallInput.marks MojoGrimoire.Check.CallInput.args_state MojoGrimoire.Check.CallInput.whole_owned (fingerprint := "3664640880127741895")
A whole argument list may name the same variable several times. Successful reachable argument matching proves every named input initialized and produces its locations in order with the current change mark. An owned one may be destroyed after its last use.
:::
