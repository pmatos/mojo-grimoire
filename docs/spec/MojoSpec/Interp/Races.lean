import VersoManual
import MojoGrimoire.Interp.Races
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Data races: readable blocks" =>

:::moduleDocs
:::

Two accesses to one place race when they are made by two threads, one of them
writes, they are not both operations on an atomic value, and nothing says that
one comes before the other. The language gives such a program no meaning.

:::readable MojoGrimoire.Interp.Times MojoGrimoire.Interp.Times.at_ MojoGrimoire.Interp.Times.raise MojoGrimoire.Interp.Times.join MojoGrimoire.Interp.Times.after?
*Definition: times.* Each thread counts its own time, and knows for every other
thread up to which time that one's steps come before its own. A thread knows of
an access when it knows the time at which the other thread made it.
:::

:::readable MojoGrimoire.Interp.AccessKind MojoGrimoire.Interp.AccessKind.conflicts
*Definition: which accesses can race.* A write can race with every access.
Two reads never race, and nor do two operations on an atomic value. A plain read
can race with an operation that writes the value.
:::

:::readable MojoGrimoire.Interp.Marks MojoGrimoire.Interp.Marks.times MojoGrimoire.Interp.Marks.add MojoGrimoire.Interp.Marks.race? MojoGrimoire.Interp.PlaceMarks
*Definition: the marks of a place.* A place keeps the last time at which each
thread made each kind of access to it. An access races when one of the marks
has a time that its thread does not know. The length of a list and its elements
are different places, although both are parts of the list.
:::

:::readable MojoGrimoire.Interp.Races MojoGrimoire.Interp.Races.now MojoGrimoire.Interp.Races.begin MojoGrimoire.Interp.Races.tick MojoGrimoire.Interp.Races.learn MojoGrimoire.Interp.Races.start MojoGrimoire.Interp.Races.ended
*Rule: threads and what they know.* A new thread knows all that its maker knew.
A thread that waited for the end of another one knows all that this one knew.
After a thread has handed on what it knows, its time moves on, so that what it
does later is not among it.
:::

:::readable MojoGrimoire.Interp.Races.tracks MojoGrimoire.Interp.Races.markedPath MojoGrimoire.Interp.Races.reachedPaths MojoGrimoire.Interp.Races.mark MojoGrimoire.Interp.Races.isAtomic MojoGrimoire.Interp.Races.access MojoGrimoire.Interp.Race MojoGrimoire.Interp.Race.text
*Rule: an access.* An access to a place is also one to every part of it, and to
the places that hold it. An access to a value made of the bytes of several
numbers is one to each of these numbers, and an access to a field or an element of such a value is one to the
numbers that this part has bytes of. The end of a value counts as a write.
No marks are kept for a variable that no pointer leads to, which only its own
thread can use.
What is said of a race names the place, both uses and both threads.
:::

:::readable MojoGrimoire.Interp.Races.acquire MojoGrimoire.Interp.Races.release MojoGrimoire.Interp.Races.fence
*Rule: what atomic values hand on.* An operation that writes an atomic value
with a releasing order leaves there what its thread knows. An operation that
reads the value with an acquiring order learns it. One that reads and writes
also keeps what it found there. A write with the order `relaxed` leaves
nothing, except what its thread knew at its last releasing fence. A fence that
acquires learns what the earlier `relaxed` reads of its thread have found.
:::

```pins
MojoGrimoire.Interp.Times 7204675457484741992

MojoGrimoire.Interp.Times.at_ 17099047464924232841

MojoGrimoire.Interp.Times.raise 16369646851571139695

MojoGrimoire.Interp.Times.join 1002961720561972076

MojoGrimoire.Interp.Times.after? 15874632553603554374

MojoGrimoire.Interp.AccessKind 2206906183483731293

MojoGrimoire.Interp.AccessKind.conflicts 16573567059250660463

MojoGrimoire.Interp.Marks 17420498981383881917

MojoGrimoire.Interp.Marks.times 7214375245860220307

MojoGrimoire.Interp.Marks.add 16195827015808748920

MojoGrimoire.Interp.Marks.race? 4515107422933610726

MojoGrimoire.Interp.PlaceMarks 17514666249159019000

MojoGrimoire.Interp.Races 5874360772196544119

MojoGrimoire.Interp.Races.now 8708548693156350884

MojoGrimoire.Interp.Races.begin 12767640182189738214

MojoGrimoire.Interp.Races.tick 18114582801831578619

MojoGrimoire.Interp.Races.learn 14539934631230817653

MojoGrimoire.Interp.Races.start 1570565010517877090

MojoGrimoire.Interp.Races.ended 2283185256185572159

MojoGrimoire.Interp.Races.tracks 12879261613565833390

MojoGrimoire.Interp.Races.markedPath 2676117579778501795

MojoGrimoire.Interp.Races.reachedPaths 3308946061380965616

MojoGrimoire.Interp.Races.mark 4810763822946133969

MojoGrimoire.Interp.Races.isAtomic 8978154889714919746

MojoGrimoire.Interp.Races.access 4452698169197417681

MojoGrimoire.Interp.Race 9868880324459584980

MojoGrimoire.Interp.Races.acquire 17705800871315313113

MojoGrimoire.Interp.Races.release 17496585819632325487

MojoGrimoire.Interp.Races.fence 16124177696055004302

MojoGrimoire.Interp.Race.text 9338997961736880912
```
