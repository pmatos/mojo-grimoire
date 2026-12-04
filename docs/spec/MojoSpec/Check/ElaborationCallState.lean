import VersoManual
import MojoGrimoire.Check.ElaborationCallState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "State observations during calls" =>

:::moduleDocs (fingerprint := "10402399556796902140")
:::

:::readable MojoGrimoire.Check.CallInput.bind_success MojoGrimoire.Check.CallInput.Preserves MojoGrimoire.Check.CallInput.ReadOnly MojoGrimoire.Check.CallInput.storage MojoGrimoire.Check.CallInput.SameStorage (fingerprint := "9201742024121796029")
A successful call step has a definite intermediate state. Some steps preserve the complete state. Others preserve all variable records, reachability and the current validation phase while allowing the history of earlier changes or invalidations to grow.
:::

:::readable MojoGrimoire.Check.CallInput.Preserves.pure MojoGrimoire.Check.CallInput.Preserves.throw MojoGrimoire.Check.CallInput.Preserves.bind MojoGrimoire.Check.CallInput.Preserves.get MojoGrimoire.Check.CallInput.Preserves.lift MojoGrimoire.Check.CallInput.Preserves.loop MojoGrimoire.Check.CallInput.Preserves.observed (fingerprint := "16144498401768747270")
Reading existing information preserves it. A sequence of successful steps retains each observation preserved by every step. This property also holds through an iteration that can end early.
:::
