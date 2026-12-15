import VersoManual
import MojoGrimoire.Check.CallPlan
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins of nested calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Probe.Node MojoGrimoire.Check.Probe.Marks MojoGrimoire.Check.Probe.Args
An argument carries its locations and the validation of its value or
reference. An argument list also gives the places a call may change,
those it takes by reference, and the points at which each was read.
:::

:::readable MojoGrimoire.Check.Probe.Node.probeLoc MojoGrimoire.Check.Probe.Node.normal
The result for each reference is selected using the current rule for
temporary origins, and is the location the argument names.
:::

:::readable MojoGrimoire.Check.Probe.Node.pass MojoGrimoire.Check.Probe.Node.pass_eq MojoGrimoire.Check.Probe.Node.cons
Passing a nested call checks its convention and type. For example, a
mutable parameter requires a mutable location when the argument gives
a reference. Later arguments retain their order, including for errors
that wait until their own expressions have been typed.
:::

:::readable MojoGrimoire.Check.Probe.Args.finish MojoGrimoire.Check.Probe.Args.finish_eq MojoGrimoire.Check.Probe.Args.call MojoGrimoire.Check.Probe.Args.call_eq
After the arguments are evaluated, a call follows the same completion
rule whether its origins are saved or determined anew. It reads its
locations, loads pending getters, releases literal cleanup, consumes its
transferred arguments and then determines and records its changes.
Using the saved origins leaves this order, the resulting state and every
rejection unchanged.
:::

:::readable MojoGrimoire.Check.Probe.Args.loc MojoGrimoire.Check.Probe.Args.loc_eq MojoGrimoire.Check.Probe.Args.node MojoGrimoire.Check.Probe.Node.unary MojoGrimoire.Check.Probe.Node.binary MojoGrimoire.Check.Probe.prepare MojoGrimoire.Check.Probe.prepareArgs MojoGrimoire.Check.Probe.prepared MojoGrimoire.Check.Probe.checkExprAs_eq_prepared
The origins of a chain of calls can be determined from the inside
out. If `identity` returns a reference to its argument,
`identity(identity(a))` points into the same places as `a`.
The resulting validation agrees with validation of the original
expression for every initial state.
:::

```pins
MojoGrimoire.Check.Probe.Node 7928790348446457996

MojoGrimoire.Check.Probe.Marks 8057262462129223847

MojoGrimoire.Check.Probe.Args 1554751526651113459

MojoGrimoire.Check.Probe.Node.probeLoc 5849488844412309369

MojoGrimoire.Check.Probe.Node.normal 15904214138484454369

MojoGrimoire.Check.Probe.Node.pass 15287968499500409914

MojoGrimoire.Check.Probe.Node.pass_eq 11885216859549063021

MojoGrimoire.Check.Probe.Node.cons 16854394648697568213

MojoGrimoire.Check.Probe.Args.finish 6330781009326129579

MojoGrimoire.Check.Probe.Args.finish_eq 16604520706737950064

MojoGrimoire.Check.Probe.Args.call 16912883873097318858

MojoGrimoire.Check.Probe.Args.call_eq 287232402836476112

MojoGrimoire.Check.Probe.Args.loc 5977053231922842593

MojoGrimoire.Check.Probe.Args.loc_eq 980057891015948704

MojoGrimoire.Check.Probe.Args.node 6435969633519877237

MojoGrimoire.Check.Probe.Node.unary 8298455442066994057

MojoGrimoire.Check.Probe.Node.binary 11970414150663538579

MojoGrimoire.Check.Probe.prepare 157817234680954319

MojoGrimoire.Check.Probe.prepareArgs 7362791920344974669

MojoGrimoire.Check.Probe.prepared 9047217898039460730

MojoGrimoire.Check.Probe.checkExprAs_eq_prepared 557822994282693510
```
