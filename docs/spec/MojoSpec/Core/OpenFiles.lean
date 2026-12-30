import VersoManual
import MojoGrimoire.Core.OpenFiles
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.OpenFiles` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Open files: readable blocks" =>

:::moduleDocs
:::

A program names an open file by its descriptor, a number. The operations on open files take this number, and an
error says that no open file has it.

:::readable MojoGrimoire.Core.System.freeDescriptor MojoGrimoire.Core.System.addOpen MojoGrimoire.Core.System.asksDirectory MojoGrimoire.Core.System.openFile MojoGrimoire.Core.System.closeFile
*Definition: opening and closing.* A file is opened with the lowest number
that is free. The program may ask that a missing file is made, though not the
directory that it stands in, and that the bytes of a file are dropped. It may also
ask for an error when the file is there already, when the path does not lead to a
directory, or when it ends at a link. A
directory can be opened only to read, and reading it is then an error. A path
that ends in `/` asks for a directory, so it cannot make a file, also when it is
the path of a link.
Closing a descriptor frees its number.
:::

:::readable MojoGrimoire.Core.System.copyTo MojoGrimoire.Core.System.duplicate
*Definition: copies.* A copy of a descriptor stands for the same open file. It gets the lowest free number from a
given one on, or a number that the program names. An open file that had this number before is closed. Whether
another program gets the copy is said for the copy alone.
:::

:::readable MojoGrimoire.Core.System.makePipe
*Definition: making a pipe.* A new pipe has two descriptors, with the two lowest free numbers. The first is for
reading and the second for writing.
:::

:::readable MojoGrimoire.Core.System.enterDirectory
*Definition: entering a directory.* A descriptor of a directory can say what the working directory is.
:::

:::readable MojoGrimoire.Core.System.contents MojoGrimoire.Core.System.changeOpen MojoGrimoire.Core.System.moveTo MojoGrimoire.Core.System.readWith MojoGrimoire.Core.System.read MojoGrimoire.Core.System.readLine
*Definition: reading.* Reading gives bytes from the position on, and moves the
position past them, also for the copies of the descriptor. It stops after the number of bytes asked for, or after the
first line feed when a line is read, and at the end in any case. At the end,
or past it, it gives no byte. `/dev/null` is always at its end. What is read from a
pipe is gone from it. An empty pipe is at its end once no descriptor can write to it, and
before that the read would wait for ever, which is outside the subset. So is a read up to the end
of a pipe that a descriptor can still write to.
:::

:::readable MojoGrimoire.Core.Whence MojoGrimoire.Core.System.seek
*Definition: moving the position.* The new position is counted from the start
of the file, from the present position or from the end. It may lie past the
end, but not before the start. Standard input and pipes have no position, so
moving it is an error. In `/dev/null` it is always 0. The end of a directory is
outside the subset, and so is a move in one of the two outputs.
:::

:::readable MojoGrimoire.Core.overwrite MojoGrimoire.Core.System.write
*Definition: writing.* Bytes are written from the position on, over those that
are there and past the end of the file, and the position moves behind them. If
the position lies past the end, zeros fill the gap. A file opened to append
takes them at its end, wherever the position is. What is written to `/dev/null` is
lost. A write to a pipe that nobody can read is an error, which ends the program. A write that has to wait for room
in a pipe is outside the subset, and so is a change of a file that the program has in its memory.
:::

:::readable MojoGrimoire.Core.System.flushFile
*Definition: flushing a file.* A `print` with `flush=True` to a file that is open for writing makes the file one that
appends: its position moves to the end, and all that is written later goes to the end.
:::

```pins
MojoGrimoire.Core.System.freeDescriptor 10909507313277215729

MojoGrimoire.Core.System.addOpen 17570607257635012420

MojoGrimoire.Core.System.asksDirectory 5623205950262230703

MojoGrimoire.Core.System.openFile 4281072869210819583

MojoGrimoire.Core.System.closeFile 9548633369440385607

MojoGrimoire.Core.System.copyTo 8686079390156536961

MojoGrimoire.Core.System.duplicate 16808748176018245339

MojoGrimoire.Core.System.makePipe 14654367592579287212

MojoGrimoire.Core.System.enterDirectory 14875214561714056644

MojoGrimoire.Core.System.contents 9532775384075603311

MojoGrimoire.Core.System.changeOpen 3482769444770502936

MojoGrimoire.Core.System.moveTo 15332833867271436141

MojoGrimoire.Core.System.readWith 1897835097042387440

MojoGrimoire.Core.System.read 13159390722762187601

MojoGrimoire.Core.System.readLine 18319028794026105232

MojoGrimoire.Core.Whence 3905589458086774113

MojoGrimoire.Core.System.seek 17173630529583046027

MojoGrimoire.Core.overwrite 3912827730881489914

MojoGrimoire.Core.System.write 8902600749308915536

MojoGrimoire.Core.System.flushFile 17114533432475179737
```
