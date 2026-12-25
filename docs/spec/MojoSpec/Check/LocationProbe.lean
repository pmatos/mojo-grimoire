import VersoManual
import MojoGrimoire.Check.LocationProbe
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When origins stay the same" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Probe.Stable MojoGrimoire.Check.Probe.Stable.ret MojoGrimoire.Check.Probe.Stable.bind MojoGrimoire.Check.Probe.Stable.read
A question about a location is stable when it leaves the state
unchanged and gives the same answer in any two states with the same
variables. An answer independent of the state is stable. Reading only
the variables and combining stable questions preserve stability.
:::

:::readable MojoGrimoire.Check.Probe.find MojoGrimoire.Check.Probe.place MojoGrimoire.Check.Probe.probe MojoGrimoire.Check.Probe.element (pin := MojoGrimoire.Check.computedElement) (pin := MojoGrimoire.Check.intElem)
The variables in scope determine which binding a name finds. Together
with the declarations they determine the type of a place, including its
fields and subscripts, or the absence of that type. They also determine
whether a name denotes a struct that lacks the requested member. Thus
both states agree on which subscripts select integer lanes or range elements.
:::

:::readable MojoGrimoire.Check.Probe.location MojoGrimoire.Check.Probe.argsStable MojoGrimoire.Check.Probe.self_stable
For a fixed rule for mutability and the same treatment of temporary
arguments, a place has the same origins in both states. A function or
method returning a reference inherits this property from the arguments
named in its origin, including the receiver.
:::

:::readable MojoGrimoire.Check.Probe.compareVars MojoGrimoire.Check.Probe.Result MojoGrimoire.Check.Probe.Snapshot MojoGrimoire.Check.Probe.memo MojoGrimoire.Check.Probe.Snapshot.read MojoGrimoire.Check.Probe.memo_eq
A location either supplies its possible places and their mutability
or is absent. A saved answer can be used again if the variables and the
strictness of origin checking agree. Otherwise the question is answered
in the new state. Both ways give the same result as asking afresh.
:::

:::readable MojoGrimoire.Check.Probe.passedMutable_stable MojoGrimoire.Check.Probe.memo_loc
Whether a place passes on a reference that permits a change is stable
for the same variables, so a location, with that answer, can be saved
and used again.
:::

```pins
MojoGrimoire.Check.Probe.Stable 6771282735012013157

MojoGrimoire.Check.Probe.Stable.ret 14791449302570454013

MojoGrimoire.Check.Probe.Stable.bind 9014245794724313475

MojoGrimoire.Check.Probe.Stable.read 16304136592686176434

MojoGrimoire.Check.Probe.find 8430549571618312252

MojoGrimoire.Check.Probe.place 14868647627736807554

MojoGrimoire.Check.Probe.probe 1046892367109207741

MojoGrimoire.Check.Probe.element 6765496763037489809

MojoGrimoire.Check.Probe.location 5155460983339809180

MojoGrimoire.Check.Probe.argsStable 3697055462035393845

MojoGrimoire.Check.Probe.compareVars 2782485182648681043

MojoGrimoire.Check.Probe.Result 1486807902550770233

MojoGrimoire.Check.Probe.Snapshot 13979423903363727298

MojoGrimoire.Check.Probe.memo 16552161460978260692

MojoGrimoire.Check.Probe.Snapshot.read 17079990174370681066

MojoGrimoire.Check.Probe.memo_eq 15914885255419129883

MojoGrimoire.Check.Probe.memo_loc 7669018083790451254

MojoGrimoire.Check.Probe.passedMutable_stable 6722734714185896804

MojoGrimoire.Check.computedElement 5651054008451001870

MojoGrimoire.Check.intElem 13305846654439569948

MojoGrimoire.Check.Probe.self_stable 1824824929223358060
```
