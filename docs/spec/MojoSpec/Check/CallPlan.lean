import VersoManual
import MojoGrimoire.Check.CallPlan
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Origins of nested calls" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Probe.Node MojoGrimoire.Check.Probe.Marks MojoGrimoire.Check.Probe.Args MojoGrimoire.Check.Probe.argMisfit MojoGrimoire.Check.Probe.map_argMisfit
An argument carries its locations and the validation of its value or
reference. An argument list also gives the places a call may change,
those it takes by reference, and the points at which each was read. For
arguments that have turns it also gives the check of each alone.
:::

:::readable MojoGrimoire.Check.Probe.Node.probeLoc MojoGrimoire.Check.Probe.Node.normal
The result for each reference is selected using the current rule for
temporary origins, and is the location the argument names.
:::

:::readable MojoGrimoire.Check.Probe.Node.pass MojoGrimoire.Check.Probe.Node.pass_eq MojoGrimoire.Check.Probe.Node.cons
Passing a nested call checks its convention and type. For example, a
mutable parameter requires a mutable location when the argument gives
a reference, but for a subscript read late not taken in its turn whose
reference may not be changed through, and a subscript read late, the
temporary that its setter stores back (`lateMutArg`). Later arguments retain their order, including for errors
that wait until their own expressions have been typed.
The targets of a pointer that is passed are locations of the call.
:::

:::readable MojoGrimoire.Check.Probe.Args.finish MojoGrimoire.Check.Probe.Args.finish_eq MojoGrimoire.Check.Probe.Args.call MojoGrimoire.Check.Probe.Args.call_eq
The same call rules govern signatures for String operations and
functions of the program. After the arguments are evaluated, a call
follows the same completion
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
expression for every initial state. This holds both when locating
the result and when reading it. Arguments keep their ordinary
access requirements in both cases.
:::

```pins
MojoGrimoire.Check.Probe.Node 11729274756574199203

MojoGrimoire.Check.Probe.Marks 3702313091920147818

MojoGrimoire.Check.Probe.Args 7598943751499786803

MojoGrimoire.Check.Probe.Node.probeLoc 6286004635662847229

MojoGrimoire.Check.Probe.Node.normal 15904214138484454369

MojoGrimoire.Check.Probe.Node.pass 10586267305604466415

MojoGrimoire.Check.Probe.Node.pass_eq 16995647905046547897

MojoGrimoire.Check.Probe.Node.cons 10585988600900039529


MojoGrimoire.Check.Probe.Args.finish 6504370744931338091

MojoGrimoire.Check.Probe.Args.finish_eq 16604520706737950064

MojoGrimoire.Check.Probe.Args.call 13774381441601803369

MojoGrimoire.Check.Probe.Args.call_eq 2666198273100094695

MojoGrimoire.Check.Probe.Args.loc 16286783067579005726

MojoGrimoire.Check.Probe.Args.loc_eq 980057891015948704

MojoGrimoire.Check.Probe.Args.node 13528001151042478893

MojoGrimoire.Check.Probe.Node.unary 13447728635602378813

MojoGrimoire.Check.Probe.Node.binary 14246388851567357345

MojoGrimoire.Check.Probe.prepare 5008295457492917375

MojoGrimoire.Check.Probe.prepareArgs 7249221329783471524

MojoGrimoire.Check.Probe.prepared 12529943203299314436

MojoGrimoire.Check.Probe.checkExprAs_eq_prepared 11936816096906409270

MojoGrimoire.Check.Probe.argMisfit 13780779662917408892

MojoGrimoire.Check.Probe.map_argMisfit 14162697327055952377
```
