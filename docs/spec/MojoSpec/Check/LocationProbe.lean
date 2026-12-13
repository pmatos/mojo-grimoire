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

:::readable MojoGrimoire.Check.Probe.find MojoGrimoire.Check.Probe.place MojoGrimoire.Check.Probe.probe MojoGrimoire.Check.Probe.element
The variables in scope determine which binding a name finds. Together
with the declarations they determine the type of a place, including its
fields and subscripts, or the absence of that type. They also determine
whether a name denotes a struct that lacks the requested member. Thus the same
subscript is recognized as an element of an `Int` in either state.
:::

:::readable MojoGrimoire.Check.Probe.location MojoGrimoire.Check.Probe.argsStable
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

:::readable MojoGrimoire.Check.Probe.mutable MojoGrimoire.Check.Probe.mutable_stable MojoGrimoire.Check.Probe.memo_loc
Two questions about mutability matter here. A reference can be known
to permit a change, or it can be possible that it permits a change.
Each answer is stable for the same variables, so each can be saved
independently.
:::

```pins
MojoGrimoire.Check.Probe.Stable 22383018939933961

MojoGrimoire.Check.Probe.Stable.ret 14791449302570454013

MojoGrimoire.Check.Probe.Stable.bind 9014245794724313475

MojoGrimoire.Check.Probe.Stable.read 16304136592686176434

MojoGrimoire.Check.Probe.find 8430549571618312252

MojoGrimoire.Check.Probe.place 14868647627736807554

MojoGrimoire.Check.Probe.probe 1046892367109207741

MojoGrimoire.Check.Probe.element 6765496763037489809

MojoGrimoire.Check.Probe.location 5155460983339809180

MojoGrimoire.Check.Probe.argsStable 17641839703958211597

MojoGrimoire.Check.Probe.compareVars 13411599611017832856

MojoGrimoire.Check.Probe.Result 2138849418079379140

MojoGrimoire.Check.Probe.Snapshot 13979423903363727298

MojoGrimoire.Check.Probe.memo 11661690189085619793

MojoGrimoire.Check.Probe.Snapshot.read 13857878374707428843

MojoGrimoire.Check.Probe.memo_eq 15914885255419129883

MojoGrimoire.Check.Probe.mutable 15307303897911279767

MojoGrimoire.Check.Probe.mutable_stable 1899816864386174141

MojoGrimoire.Check.Probe.memo_loc 1290151012242663293
```
