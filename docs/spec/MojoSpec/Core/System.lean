import VersoManual
import MojoGrimoire.Core.System
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.System` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "What surrounds a run: readable blocks" =>

:::moduleDocs
:::

A program can read files, its standard input, its arguments and the
variables of its environment, and it can change some of them. The language
does not say what a program finds there, or what a clock shows. A run is therefore a function of the
program and of its *surroundings*. With none given, a program finds an empty
directory, an empty input, no variables, and no argument but its own name.

:::readable MojoGrimoire.Core.System MojoGrimoire.Core.FilePlace MojoGrimoire.Core.OpenFile MojoGrimoire.Core.OpenTarget MojoGrimoire.Core.OpenMode
*Definition: the surroundings.* The files and the directories stand below the
directory where the program runs, each named by the way that leads to it, a
list of names. An open file has a *descriptor*, a number, by which the program
names it. It stands for standard input, a file or a directory, and it holds
what the program may do with it and a position, the index of the next byte to
read or write. Two descriptors of one file have a position each. The number 0
stands for standard input from the start. The number 1 stands for what the
program prints, which is no part of its surroundings. The number 2 stands for
the standard error output, whose texts are kept with them. What the C library
keeps, such as the number of its last error, stands with them too, and so does
the order in which the threads of the program take turns, and what becomes of a
data race.
:::

:::readable MojoGrimoire.Core.Answer MojoGrimoire.Core.FileError MojoGrimoire.Core.FileError.number
*Definition: answers.* An operation on the surroundings gives a result, or one
of a few errors, each with a number. Where the surroundings do not say what
the answer is, the operation is outside the subset.
:::

:::readable MojoGrimoire.Core.variableName MojoGrimoire.Core.System.variable? MojoGrimoire.Core.System.setVariable MojoGrimoire.Core.System.unsetVariable
*Definition: variables.* A variable has a name and a text. A name is not empty
and has no `=` in it. Setting a variable that exists replaces its text only
when the program asks for that. Removing one that does not exist changes
nothing.
:::

:::readable MojoGrimoire.Core.clockStep MojoGrimoire.Core.System.readClock MojoGrimoire.Core.System.wait
*Definition: the clock.* The clock shows a number of nanoseconds. Each reading
moves it on by 1000, and a wait by the time asked for, rounded up. So the clock never
goes back, and a program that reads it until some time has passed ends. The
language allows any other clock that never goes back.
:::

:::readable MojoGrimoire.Core.Entry MojoGrimoire.Core.System.entry MojoGrimoire.Core.System.follow MojoGrimoire.Core.System.resolve MojoGrimoire.Core.System.find
*Definition: paths.* A path is a text, names with `/` between them. It is
followed from the directory where the program runs, one name after the other.
An empty name and `.` stay where they are, and `..` goes back by one. Every
name but the last must lead to a directory. An empty path leads nowhere. A
path that starts with `/`, or that goes back from the first directory, is
outside the subset.
:::

:::readable MojoGrimoire.Core.System.makeDirectories MojoGrimoire.Core.System.makeDirectories.go
*Definition: making directories.* This makes the directory that a path names,
with every directory missing on the way to it.
:::

:::readable MojoGrimoire.Core.System.freeDescriptor MojoGrimoire.Core.System.openFile MojoGrimoire.Core.System.closeFile
*Definition: opening and closing.* A file is opened with the lowest number
that is free. The program may ask that a missing file is made, though not the
directory that it stands in, and that the bytes of a file are dropped. A
directory can be opened only to read, and reading it is then an error.
Closing a descriptor frees its number.
:::

:::readable MojoGrimoire.Core.System.contents MojoGrimoire.Core.System.moveTo MojoGrimoire.Core.System.readWith MojoGrimoire.Core.System.read MojoGrimoire.Core.System.readLine
*Definition: reading.* Reading gives bytes from the position on, and moves the
position past them. It stops after the number of bytes asked for, or after the
first line feed when a line is read, and at the end in any case. At the end,
or past it, it gives no byte.
:::

:::readable MojoGrimoire.Core.Whence MojoGrimoire.Core.System.seek
*Definition: moving the position.* The new position is counted from the start
of the file, from the present position or from the end. It may lie past the
end, but not before the start. Standard input and directories have no position
that a program can set.
:::

:::readable MojoGrimoire.Core.overwrite MojoGrimoire.Core.System.write
*Definition: writing.* Bytes are written from the position on, over those that
are there and past the end of the file, and the position moves behind them. If
the position lies past the end, zeros fill the gap. A file opened to append
takes them at its end, wherever the position is.
:::

```pins
MojoGrimoire.Core.System 17350444037168073015

MojoGrimoire.Core.FilePlace 12546638905021881111

MojoGrimoire.Core.OpenFile 5852193909157002036

MojoGrimoire.Core.OpenTarget 7590933773303879236

MojoGrimoire.Core.OpenMode 5883807808255765782

MojoGrimoire.Core.Answer 13096176901483341445

MojoGrimoire.Core.FileError 11268662824269521319

MojoGrimoire.Core.FileError.number 8237973211511820403

MojoGrimoire.Core.variableName 14642899392740292543

MojoGrimoire.Core.System.variable? 16265508316040175229

MojoGrimoire.Core.System.setVariable 4718084357759250806

MojoGrimoire.Core.System.unsetVariable 2931959407779354436

MojoGrimoire.Core.Entry 13451626960122503625

MojoGrimoire.Core.System.entry 3860680645496393832

MojoGrimoire.Core.System.follow 3315941113635354093

MojoGrimoire.Core.System.resolve 8936482835654901232

MojoGrimoire.Core.System.find 1689587651543457610

MojoGrimoire.Core.System.makeDirectories 385335651725723609

MojoGrimoire.Core.System.makeDirectories.go 128003558891871305

MojoGrimoire.Core.System.freeDescriptor 3626690673922572674

MojoGrimoire.Core.System.openFile 18444239370203072405

MojoGrimoire.Core.System.closeFile 9548633369440385607

MojoGrimoire.Core.System.contents 2384305177014868986

MojoGrimoire.Core.System.moveTo 14508011609921902118

MojoGrimoire.Core.System.readWith 12950909040096233595

MojoGrimoire.Core.System.read 6955147194473486501

MojoGrimoire.Core.System.readLine 3806060170895293010

MojoGrimoire.Core.Whence 3905589458086774113

MojoGrimoire.Core.System.seek 4531919966630327727

MojoGrimoire.Core.overwrite 3912827730881489914

MojoGrimoire.Core.System.write 8104431973696040041

MojoGrimoire.Core.clockStep 1240302353896070995

MojoGrimoire.Core.System.readClock 15240905969291956142

MojoGrimoire.Core.System.wait 9201655664747164054
```
