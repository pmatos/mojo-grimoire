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

:::readable MojoGrimoire.Check.Probe.Node.probeLoc MojoGrimoire.Check.Probe.Node.normal MojoGrimoire.Check.Probe.Node.possible
The result for each reference is selected using the current rule for
temporary origins. The two forms preserve the distinction between an
actual permission to change a place and a possible permission.
:::

:::readable MojoGrimoire.Check.Probe.Node.pass MojoGrimoire.Check.Probe.Node.pass_eq MojoGrimoire.Check.Probe.Node.cons
Passing a nested call checks its convention and type. For example, a
mutable parameter requires a mutable location when the argument gives
a reference. A mutable reference with several origins also counts as
a mutable loan when passed by `read` for the exclusivity check.
Later arguments retain their order, including for errors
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
MojoGrimoire.Check.Probe.Node 3098357466371752228

MojoGrimoire.Check.Probe.Marks 8057262462129223847

MojoGrimoire.Check.Probe.Args 14004619719846838780

MojoGrimoire.Check.Probe.Node.probeLoc 5097900474033279357

MojoGrimoire.Check.Probe.Node.normal 13505900768339042785

MojoGrimoire.Check.Probe.Node.possible 17247290490611039977

MojoGrimoire.Check.Probe.Node.pass 16634293436650017898

MojoGrimoire.Check.Probe.Node.pass_eq 11885216859549063021

MojoGrimoire.Check.Probe.Node.cons 3365086683471475865

MojoGrimoire.Check.Probe.Args.finish 6330781009326129579

MojoGrimoire.Check.Probe.Args.finish_eq 16604520706737950064

MojoGrimoire.Check.Probe.Args.call 2200751982907321669

MojoGrimoire.Check.Probe.Args.call_eq 287232402836476112

MojoGrimoire.Check.Probe.Args.loc 12468783040127424825

MojoGrimoire.Check.Probe.Args.loc_eq 5356778433514672817

MojoGrimoire.Check.Probe.Args.node 5283490360873698256

MojoGrimoire.Check.Probe.Node.unary 15754398599453290345

MojoGrimoire.Check.Probe.Node.binary 15337369200362063779

MojoGrimoire.Check.Probe.prepare 16891294275653818364

MojoGrimoire.Check.Probe.prepareArgs 10955968380404086975

MojoGrimoire.Check.Probe.prepared 9047217898039460730

MojoGrimoire.Check.Probe.checkExprAs_eq_prepared 557822994282693510
```
