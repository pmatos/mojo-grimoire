import VersoManual
import MojoGrimoire.Core.ThreadOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of turns: readable blocks" =>

:::moduleDocs
:::

A program with several threads can do its steps in many orders, and the
language chooses none of them. Which one a run takes is an input of the run, so
that a run is still a function of its program and of its input.

:::readable MojoGrimoire.Core.ThreadOrder MojoGrimoire.Core.ThreadOrder.choose
*Definition: an order of turns.* The threads that can go on stand in a row. In
turn, the first of them gets the next turn. In an order that depends on a
number, that number says which one does, and the number changes with each turn.
A third kind of order departs from the order in turn at the turns that it
names, where it passes over some of the threads.
:::

:::readable MojoGrimoire.Core.departures MojoGrimoire.Core.everyOrder
*Definition: all orders.* One more departure can come at every later turn that
more than one thread could have had, and passes over one thread or more. So all
orders with a given number of departures follow from those with one fewer.
When a program ends in every order, a large enough number gives all its orders.
:::

:::readable MojoGrimoire.Core.RaceRule
*Definition: what becomes of a race.* A run stops at a data race, or it notes
the race and goes on.
:::

```pins
MojoGrimoire.Core.ThreadOrder 16688090041618056940

MojoGrimoire.Core.ThreadOrder.choose 7571145297221801634

MojoGrimoire.Core.departures 590971470173773235

MojoGrimoire.Core.everyOrder 12356946226767479825

MojoGrimoire.Core.RaceRule 11756895976644255522
```
