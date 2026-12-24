import VersoManual
import MojoGrimoire.Interp.Pausing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Pausing`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Execution in parts: readable blocks" =>

:::moduleDocs
:::

Execution can pause. It changes a state, and ends with a value or stops
with a signal, as one part of a run does after another. Between two parts
it can pause: it then gives the state and what is left to do, which goes on
from whatever state it is given. So the state can change while the
execution is paused, which is how several threads take turns. An execution
that never pauses gives its result at once.

:::readable MojoGrimoire.Interp.Part MojoGrimoire.Interp.Pausing
*Definition: a part of a run.* From a state, a part of a run comes to one
of three ends. It is done and gives a value, a signal stops it, or it
pauses and leaves what is left to do. The state is there in each of them.
:::

:::readable MojoGrimoire.Interp.Part.bind MojoGrimoire.Interp.Part.handle MojoGrimoire.Interp.Pausing.pure MojoGrimoire.Interp.Pausing.bind MojoGrimoire.Interp.Pausing.tryCatch MojoGrimoire.Interp.Pausing.ofStep
*Definition: one after the other.* The next part starts once the part
before it has given its value, and a handler once a signal has stopped it.
A pause of the first part is a pause of the whole, with the second part
still to come. A step that cannot pause is a part of a run too.
:::

:::readable MojoGrimoire.Interp.Part.alone MojoGrimoire.Interp.Pausing.pause MojoGrimoire.Interp.Pausing.run
*Definition: a run on its own.* When nothing else runs, an execution that
pauses goes on at once from the state that it left.
:::

:::readable MojoGrimoire.Interp.Part.bind_done MojoGrimoire.Interp.Part.bind_bind MojoGrimoire.Interp.Pausing.bind_eq
*Theorem: how the parts are grouped does not matter.* A part followed by
one that only gives the value again is the part itself, and of three parts
in a row either two can be taken together first.
:::

```pins
MojoGrimoire.Interp.Part 17053078707770673506

MojoGrimoire.Interp.Pausing 12506134043402162905

MojoGrimoire.Interp.Part.bind 723583354520876959

MojoGrimoire.Interp.Part.handle 395622002423788176

MojoGrimoire.Interp.Pausing.pure 13198079361411191099

MojoGrimoire.Interp.Pausing.bind 13794569128658486986

MojoGrimoire.Interp.Pausing.tryCatch 10738034681557703305

MojoGrimoire.Interp.Pausing.ofStep 1229513195697255335

MojoGrimoire.Interp.Part.alone 5563540207447949008

MojoGrimoire.Interp.Pausing.pause 16325136657849927698

MojoGrimoire.Interp.Pausing.run 2300168865420604514

MojoGrimoire.Interp.Part.bind_done 3866842624272522169

MojoGrimoire.Interp.Part.bind_bind 14775017960384958137

MojoGrimoire.Interp.Pausing.bind_eq 14698072554072637293
```
