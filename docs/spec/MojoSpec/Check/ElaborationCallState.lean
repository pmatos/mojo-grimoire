import VersoManual
import MojoGrimoire.Check.ElaborationCallState
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "State observations during calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.CallInput.bind_success MojoGrimoire.Check.CallInput.Preserves MojoGrimoire.Check.CallInput.ReadOnly MojoGrimoire.Check.CallInput.storage MojoGrimoire.Check.CallInput.SameStorage
A successful call step has a definite intermediate state. Some steps preserve the complete state. Others preserve all variable records, reachability and the current validation phase while allowing the history of earlier changes or invalidations to grow.
:::

:::readable MojoGrimoire.Check.CallInput.Preserves.pure MojoGrimoire.Check.CallInput.Preserves.throw MojoGrimoire.Check.CallInput.Preserves.bind MojoGrimoire.Check.CallInput.Preserves.get MojoGrimoire.Check.CallInput.Preserves.lift MojoGrimoire.Check.CallInput.Preserves.loop MojoGrimoire.Check.CallInput.Preserves.observed
Reading existing information preserves it. A sequence of successful steps retains each observation preserved by every step. This property also holds through an iteration that can end early.
:::

```pins
MojoGrimoire.Check.CallInput.bind_success 15284899605021883262

MojoGrimoire.Check.CallInput.Preserves 10861490990286896794

MojoGrimoire.Check.CallInput.ReadOnly 649492142221259256

MojoGrimoire.Check.CallInput.storage 1522275257184903969

MojoGrimoire.Check.CallInput.SameStorage 16801113679935032884

MojoGrimoire.Check.CallInput.Preserves.pure 6714991126209611909

MojoGrimoire.Check.CallInput.Preserves.throw 18285589907161167254

MojoGrimoire.Check.CallInput.Preserves.bind 2975655926869913445

MojoGrimoire.Check.CallInput.Preserves.get 7545683515943252339

MojoGrimoire.Check.CallInput.Preserves.lift 2296228371668533978

MojoGrimoire.Check.CallInput.Preserves.loop 9472562294175001835

MojoGrimoire.Check.CallInput.Preserves.observed 14472466938055759838
```
