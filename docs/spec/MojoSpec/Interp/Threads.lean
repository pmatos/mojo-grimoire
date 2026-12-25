import VersoManual
import MojoGrimoire.Interp.Threads
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Several threads: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Interp.Thread MojoGrimoire.Interp.lastError MojoGrimoire.Interp.Wait.over MojoGrimoire.Interp.Wait.ended
*Definition: a thread between two turns.* A thread has what is left for it to
do, and the number of its own last error in C, and may wait. A wait for another thread is over when that one has ended. A
wait for a time is over when the clock shows it. A sleep can last longer than a
program asks for, and in an order that depends on a number it may: the thread
then gets a turn at any point, and the clock moves on to its time.
:::

:::readable MojoGrimoire.Interp.passTime MojoGrimoire.Interp.nextTime
*Rule: time passes.* While a thread waits for a time, the clock moves on by one
step at each turn. When every thread waits, it moves on to the first of the
times that they wait for.
:::

:::readable MojoGrimoire.Interp.takeReady MojoGrimoire.Interp.takeTurns MojoGrimoire.Interp.runThreads
*Rule: turns.* A run starts with one thread, which runs `main`. The threads
that can go on get turns in the order of the run. A thread that has had its
turn goes to the end of the row, after the threads that it has made. The run
ends when `main` does, or when a thread stops it, with an error or with `exit`.
What the other threads have left to do is never done, and their values are not
destroyed. A run in which every thread waits for another one never ends, and is
outside the subset.
:::

:::readable MojoGrimoire.Interp.runThreads_alone
*A program with one thread.* When `main` never comes to the end of a turn, the
run does what `main` does by itself.
:::

```pins
MojoGrimoire.Interp.Thread 17668806766466368146

MojoGrimoire.Interp.Wait.over 10643041481824159595

MojoGrimoire.Interp.Wait.ended 5192474208973853269

MojoGrimoire.Interp.passTime 8246191395964337243

MojoGrimoire.Interp.nextTime 16520581171362189729

MojoGrimoire.Interp.takeReady 5702958967284730632

MojoGrimoire.Interp.takeTurns 13098165987018587124

MojoGrimoire.Interp.runThreads 15132791663582292118

MojoGrimoire.Interp.runThreads_alone 6820840881495988595

MojoGrimoire.Interp.lastError 9606374530977466078
```
