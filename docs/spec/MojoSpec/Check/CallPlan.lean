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
temporary origins. Each name denotes its innermost binding. Entering
a different scope or changing the rule for temporaries requires a fresh
determination of the location.
:::

:::readable MojoGrimoire.Check.Probe.Node.pass MojoGrimoire.Check.Probe.Node.pass_eq MojoGrimoire.Check.Probe.Node.cons
A nested call must satisfy the parameter's convention and type. For
example, passing a reference to a mutable parameter normally requires a
mutable location. Passing a whole variable to a `read` parameter uses
the innermost binding, as for `ref`. The usual argument conversions
and restrictions to literal types still apply to `read`.
A subscript read late may instead supply a temporary
that its setter stores back. Later arguments retain their order, including
for errors that wait until their own expressions have been typed.
The targets of a pointer that is passed are locations of the call.
So is each argument for a parameter `*a: *Ts` that is only read, a number too.
Two immutable borrows may overlap. Where all borrows are immutable,
their shapes cannot cause an exclusivity error. Restrictions on the
origin of a parameter still apply.
:::

:::readable MojoGrimoire.Check.Probe.Args.finish MojoGrimoire.Check.Probe.Args.finish_eq MojoGrimoire.Check.Probe.Args.call MojoGrimoire.Check.Probe.Args.call_eq
The same call rules govern signatures for String operations and
functions of the program. After the arguments are evaluated, a call
follows the same completion rule whether its origins are saved or
determined anew. When each possible place belongs to a whole, readable
variable and no change has occurred since the argument was checked,
the places remain readable together. Otherwise each place is subject
to the ordinary checks for a move or an invalidating change. A call reads its
locations, loads pending getters, releases literal cleanup, consumes its
transferred arguments and then determines and records its changes.
Using the saved origins leaves this order, the resulting state and every
rejection unchanged.
:::

:::readable MojoGrimoire.Check.Probe.Args.loc MojoGrimoire.Check.Probe.Args.loc_eq MojoGrimoire.Check.Probe.Args.node MojoGrimoire.Check.Probe.Node.unary MojoGrimoire.Check.Probe.Node.binary MojoGrimoire.Check.Probe.prepareNamed MojoGrimoire.Check.Probe.prepareList MojoGrimoire.Check.Probe.prepare MojoGrimoire.Check.Probe.prepareArgs MojoGrimoire.Check.Probe.prepared MojoGrimoire.Check.Probe.checkExprAs_eq_prepared
The origins of a chain of calls can be determined from the inside
out. If `identity` returns a reference to its argument,
`identity(identity(a))` points into the same places as `a`.
If `choose` returns a reference to either argument, the possible places
of `choose(choose(a, b), c)` are those of `a`, then `b`, then `c`.
Passing on a whole origin preserves its places in order, even when
several of them name the same variable. If `keep` returns a reference
only to its first argument and takes its second argument mutably,
`keep(keep(a, b), b)` still refers only to `a`. Each call requires
exclusive access to `b`.
The resulting validation agrees with validation of the original
expression for every initial state. This holds both when locating
the result and when reading it. Arguments keep their ordinary
access requirements in both cases.
:::

```pins
MojoGrimoire.Check.Probe.Node 8990056945987529578

MojoGrimoire.Check.Probe.Marks 3702313091920147818

MojoGrimoire.Check.Probe.Args 16852671889134470190

MojoGrimoire.Check.Probe.argMisfit 13780779662917408892

MojoGrimoire.Check.Probe.map_argMisfit 14162697327055952377

MojoGrimoire.Check.Probe.Node.probeLoc 623599927110239341

MojoGrimoire.Check.Probe.Node.normal 10421995223351760029

MojoGrimoire.Check.Probe.Node.pass 5078016162793663088

MojoGrimoire.Check.Probe.Node.pass_eq 12089077525284404682

MojoGrimoire.Check.Probe.Node.cons 11211643805041129830

MojoGrimoire.Check.Probe.Args.finish 16163431298570570341

MojoGrimoire.Check.Probe.Args.finish_eq 12155399725066019903

MojoGrimoire.Check.Probe.Args.call 16894513587159333451

MojoGrimoire.Check.Probe.Args.call_eq 10935729419058512512

MojoGrimoire.Check.Probe.Args.loc 6418246591468283734

MojoGrimoire.Check.Probe.Args.loc_eq 13756416509842871358

MojoGrimoire.Check.Probe.Args.node 7261516952500691879

MojoGrimoire.Check.Probe.Node.unary 11169118271585355417

MojoGrimoire.Check.Probe.Node.binary 2658059546852053785

MojoGrimoire.Check.Probe.prepareNamed 7085207070643464488

MojoGrimoire.Check.Probe.prepareList 2506353619982308410

MojoGrimoire.Check.Probe.prepare 2039125973742505679

MojoGrimoire.Check.Probe.prepareArgs 1359496287661683224

MojoGrimoire.Check.Probe.prepared 12529943203299314436

MojoGrimoire.Check.Probe.checkExprAs_eq_prepared 11936816096906409270
```
