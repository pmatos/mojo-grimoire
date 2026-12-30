import VersoManual
import MojoGrimoire.Core.Pipes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.Pipes` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What a pipe holds: readable blocks" =>

:::moduleDocs
:::

A pipe takes bytes at one end and gives them at the other, in the same order.

:::readable MojoGrimoire.Core.Pipe MojoGrimoire.Core.pipePage MojoGrimoire.Core.pipePages
*Definition: pipes.* A pipe holds the bytes that nobody has read yet, in at most 16 pages of 4096 bytes. For each
page it is known where its bytes end and how many of them are left.
:::

:::readable MojoGrimoire.Core.Pipe.put MojoGrimoire.Core.Pipe.drop MojoGrimoire.Core.dropFromPages
*Definition: writing and reading.* Bytes that are written go to new pages. Only the part of them that fills no whole
page goes to the last page in use, if that has room for all of it. So a pipe can be full with fewer than 65,536
bytes in it. A write for which there are not enough pages would wait for room. What is read is gone from the pipe,
and a page is free again once all its bytes are read.
:::

```pins
MojoGrimoire.Core.Pipe 10753906299699135101

MojoGrimoire.Core.pipePage 831318024643342883

MojoGrimoire.Core.pipePages 1745650823195305764

MojoGrimoire.Core.Pipe.put 5975569844505881508

MojoGrimoire.Core.Pipe.drop 7700598043571225029

MojoGrimoire.Core.dropFromPages 1227733983316073280
```
