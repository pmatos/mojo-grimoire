import VersoManual
import MojoGrimoire.Soundness.CheckerReads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validation that preserves local bindings" =>

:::moduleDocs
:::

Validating a scalar operand establishes its type and whether its variables may be read. Later operands can use the same local bindings and ownership information. A call may record the places it changes, which later operands of the same statement are validated against, and nothing else; whatever changes were recorded before, it behaves the same. A step that changes the state is described instead by what holds of its result and the state it leaves on every successful run.

:::readable MojoGrimoire.Soundness.CheckReads
A validation rule preserves its starting state when every successful application, from that state with any changes recorded, returns that state, with some changes recorded, and a result with the required property. A rejected expression supplies no result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.pure MojoGrimoire.Soundness.CheckReads.get MojoGrimoire.Soundness.CheckReads.bindGet MojoGrimoire.Soundness.CheckReads.lift MojoGrimoire.Soundness.CheckReads.fail
Using a known result or looking up the current state preserves all facts about local variables; the state looked up is the starting one, with the changes recorded so far, so a rule that looks it up preserves the state when what follows does, whatever the changes. An error prevents the rule from producing a result.
:::

:::readable MojoGrimoire.Soundness.CheckReads.bind MojoGrimoire.Soundness.CheckReads.weaken MojoGrimoire.Soundness.CheckReads.catchAll MojoGrimoire.Soundness.CheckReads.agrees
For a sequence of such rules, each result is available to the next rule in the same state, with the changes it recorded. Any consequence of the result also holds. If a rule recovers from an error, the recovery starts in the original state and must meet the same requirements. A rule that succeeds exactly where one that meets them does meets them too.
:::

:::readable MojoGrimoire.Soundness.CheckReads.flowThrow MojoGrimoire.Soundness.CheckReads.deadCall MojoGrimoire.Soundness.CheckReads.deadValue
Ownership rejection preserves the state on success. A function call
can be inspected for a consumed origin without changing the state.
Checking whether a value reads such an origin also preserves the
state when its head is neither a method call nor a release.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectAfter MojoGrimoire.Soundness.CheckReads.rejectMisfit MojoGrimoire.Soundness.CheckReads.typedFirst
If an operator already has a type mismatch, an error in an operand can take precedence. Choosing the first error still rejects the expression.
:::

:::readable MojoGrimoire.Soundness.CheckReads.rejectFolded
A test subject to the constant-folding restriction is rejected when that restriction applies. Otherwise validation continues with the same local bindings.
:::

:::readable MojoGrimoire.Soundness.CheckReads.afterAny MojoGrimoire.Soundness.CheckReads.copyLastRetry MojoGrimoire.Soundness.CheckReads.copyLast
A sequence whose second rule never succeeds, from any state, never succeeds. When a value needs an implicit copy that is not allowed, validation runs the expression again without the checks of copies, only to find what else it rejects, and then rejects it; that second run never succeeds. A rule that preserves its state therefore still preserves it, with the same results, when it reports a forbidden copy last.
:::

:::readable MojoGrimoire.Soundness.CheckReads.forIn_unit
A loop whose body preserves the state preserves it.
:::

:::readable MojoGrimoire.Soundness.CheckDoes
*Definition: what a rule does.* A postcondition `Q` holds of a validation step `x` from the state `s` when every successful run of `x` from `s` gives a result and a state that satisfy `Q`.
:::

:::readable MojoGrimoire.Soundness.CheckDoes.ofReads MojoGrimoire.Soundness.CheckDoes.bind MojoGrimoire.Soundness.CheckDoes.catchAll MojoGrimoire.Soundness.CheckDoes.never MojoGrimoire.Soundness.CheckDoes.copyLast
A step that only reads satisfies what it gives at its starting state, with the changes it recorded. Two steps in sequence satisfy what the second gives from every outcome of the first. A step with a handler for its errors satisfies what both the step and the handler give. A step that never succeeds satisfies every postcondition, so a step that reports a forbidden copy last satisfies what the step itself does.
:::

```pins
MojoGrimoire.Soundness.CheckReads.deadValue 5464054190686611519

MojoGrimoire.Soundness.CheckReads.deadCall 13255440336132210106

MojoGrimoire.Soundness.CheckReads.flowThrow 5532376460834613346

MojoGrimoire.Soundness.CheckReads 13945689867896924168

MojoGrimoire.Soundness.CheckReads.pure 4227650670986540000

MojoGrimoire.Soundness.CheckReads.get 12016047306712577939

MojoGrimoire.Soundness.CheckReads.bindGet 11344416922945062964

MojoGrimoire.Soundness.CheckReads.lift 14186939226060046109

MojoGrimoire.Soundness.CheckReads.fail 11867647917236469190

MojoGrimoire.Soundness.CheckReads.bind 12289176826374233879

MojoGrimoire.Soundness.CheckReads.weaken 14351470311882654969

MojoGrimoire.Soundness.CheckReads.catchAll 6127150496427852195

MojoGrimoire.Soundness.CheckReads.rejectAfter 17670652498795158395

MojoGrimoire.Soundness.CheckReads.rejectMisfit 12907878588067245092

MojoGrimoire.Soundness.CheckReads.typedFirst 9063830517619857479

MojoGrimoire.Soundness.CheckReads.rejectFolded 12599045911006142768

MojoGrimoire.Soundness.CheckReads.afterAny 7314421520543203954

MojoGrimoire.Soundness.CheckReads.copyLastRetry 13016330221073878270

MojoGrimoire.Soundness.CheckReads.copyLast 1305911903586279414

MojoGrimoire.Soundness.CheckReads.forIn_unit 17154028065691958456

MojoGrimoire.Soundness.CheckDoes 3611229816296738960

MojoGrimoire.Soundness.CheckDoes.ofReads 15348073115528169494

MojoGrimoire.Soundness.CheckDoes.bind 14176156881441180369

MojoGrimoire.Soundness.CheckDoes.catchAll 15662482244847905182

MojoGrimoire.Soundness.CheckDoes.never 15502794056328587115

MojoGrimoire.Soundness.CheckDoes.copyLast 14504929588064842251

MojoGrimoire.Soundness.CheckReads.agrees 972320681066530280
```
