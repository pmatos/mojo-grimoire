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

:::readable MojoGrimoire.Core.System MojoGrimoire.Core.OpenFile MojoGrimoire.Core.OpenMode
*Definition: the surroundings.* The files and the directories stand below the
directory where the program starts, each named by its place.
There is one other directory for them, the one for temporary
files, which is empty at first. A file can have further names, and a *link* is a
name that holds a path. The *working directory* is the one that paths lead from.
An open file has a *descriptor*, a number, by which the program
names it. It stands for a device, a file, a directory or one end of
a pipe, and it holds
what the program may do with it and a position, the index of the next byte to
read or write. A pipe holds the bytes that were written to it and that nobody has read yet.
Two descriptors of one file have a position each, and all of standard
input have the same one. The number 0
stands for standard input from the start. The number 1 stands for what the
program prints, which is no part of its surroundings. The number 2 stands for
the standard error output, whose texts are kept with them. The first bytes of a
character that the program writes to one of these two are kept until the others
come. The state of the
random numbers that the program shares is kept here too, and so are what the C
library keeps, such as the number of its last error, the order in which the
threads of the program take turns, and what becomes of a data race. The value that `LD_LIBRARY_PATH` had at the
start is kept, because a change of it has no effect on the libraries that are found.
:::

:::readable MojoGrimoire.Core.Answer MojoGrimoire.Core.FileError MojoGrimoire.Core.FileError.number MojoGrimoire.Core.instMonadAnswer
*Definition: answers.* An operation on the surroundings gives a result, or one
of a few errors, each with a number. Where the surroundings do not say what
the answer is, the operation is outside the subset. Of steps one after the
other, the first that gives no result says what the whole gives.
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

:::readable MojoGrimoire.Core.Entry MojoGrimoire.Core.System.entry MojoGrimoire.Core.System.start MojoGrimoire.Core.System.walk MojoGrimoire.Core.System.follow MojoGrimoire.Core.maxLinks MojoGrimoire.Core.System.resolve MojoGrimoire.Core.System.find
*Definition: paths.* A path is a text, names with `/` between them. It is
followed from the working directory, one name after the other. An empty name
and `.` stay where they are, and `..` goes back by one. Every name but the last
must lead to a directory. At a link, the path that it holds is followed from the
directory of the link, and then the rest. More than 40 links are an error. An
operation says whether it wants the link itself when that is the last name. An
empty path leads nowhere. A path that starts with `/` leads from the root of the file
system. There it finds the directory for temporary files and the devices, and
nothing where the root has no such name. What else is in a directory of the root is
outside the subset, and so is a path that goes back out of the directory where the
program starts.
:::

:::readable MojoGrimoire.Core.System.makeDirectories MojoGrimoire.Core.System.makeDirectories.go
*Definition: making directories.* This makes the directory that a path names,
with every directory missing on the way to it, and stops at the first that it
cannot make.
:::

:::readable MojoGrimoire.Core.System.freeDescriptor MojoGrimoire.Core.System.asksDirectory MojoGrimoire.Core.System.openFile MojoGrimoire.Core.System.closeFile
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

:::readable MojoGrimoire.Core.System.contents MojoGrimoire.Core.System.moveTo MojoGrimoire.Core.System.readWith MojoGrimoire.Core.System.read MojoGrimoire.Core.System.readLine
*Definition: reading.* Reading gives bytes from the position on, and moves the
position past them. It stops after the number of bytes asked for, or after the
first line feed when a line is read, and at the end in any case. At the end,
or past it, it gives no byte. `/dev/null` is always at its end. What is read from a
pipe is gone from it. An empty pipe is at its end once no descriptor can write to it, and
before that the read would wait for ever, which is outside the subset.
:::

:::readable MojoGrimoire.Core.Whence MojoGrimoire.Core.System.seek
*Definition: moving the position.* The new position is counted from the start
of the file, from the present position or from the end. It may lie past the
end, but not before the start. Standard input and pipes have no position, so
moving it is an error. In `/dev/null` it is always 0. The end of a directory is
outside the subset.
:::

:::readable MojoGrimoire.Core.overwrite MojoGrimoire.Core.pipeRoom MojoGrimoire.Core.System.write
*Definition: writing.* Bytes are written from the position on, over those that
are there and past the end of the file, and the position moves behind them. If
the position lies past the end, zeros fill the gap. A file opened to append
takes them at its end, wherever the position is. What is written to `/dev/null` is
lost. A pipe holds up to 65,536 bytes. A write that has to wait for room, and one to a
pipe that nobody can read, are outside the subset, and so is a change of a file that
the program has in its memory.
:::

```pins
MojoGrimoire.Core.System 13174476632612653828

MojoGrimoire.Core.OpenFile 5852193909157002036

MojoGrimoire.Core.OpenMode 5281438827313782687

MojoGrimoire.Core.Answer 13096176901483341445

MojoGrimoire.Core.FileError 7534565905756538066

MojoGrimoire.Core.FileError.number 10531993736449263259

MojoGrimoire.Core.variableName 14642899392740292543

MojoGrimoire.Core.System.variable? 16265508316040175229

MojoGrimoire.Core.System.setVariable 4718084357759250806

MojoGrimoire.Core.System.unsetVariable 2931959407779354436

MojoGrimoire.Core.Entry 9077549478008522538

MojoGrimoire.Core.System.entry 17648644729894290262

MojoGrimoire.Core.System.follow 9064855992266055940

MojoGrimoire.Core.System.resolve 1708185190400424375

MojoGrimoire.Core.System.find 12404386830352039778

MojoGrimoire.Core.System.makeDirectories 17813829441193257268

MojoGrimoire.Core.System.makeDirectories.go 16801339735623138325

MojoGrimoire.Core.System.freeDescriptor 3626690673922572674

MojoGrimoire.Core.System.openFile 16860605395690361074

MojoGrimoire.Core.System.closeFile 9548633369440385607

MojoGrimoire.Core.System.contents 3657828366752135694

MojoGrimoire.Core.System.moveTo 4744411398953285667

MojoGrimoire.Core.System.readWith 2083791364819751837

MojoGrimoire.Core.System.read 6955147194473486501

MojoGrimoire.Core.System.readLine 3806060170895293010

MojoGrimoire.Core.Whence 3905589458086774113

MojoGrimoire.Core.System.seek 16630420954050277830

MojoGrimoire.Core.overwrite 3912827730881489914

MojoGrimoire.Core.System.write 12667603426555728402

MojoGrimoire.Core.clockStep 1240302353896070995

MojoGrimoire.Core.System.readClock 15240905969291956142

MojoGrimoire.Core.System.wait 9201655664747164054

MojoGrimoire.Core.instMonadAnswer 6998031804836495637

MojoGrimoire.Core.System.start 3387441170080129676

MojoGrimoire.Core.System.walk 3138213981055231528

MojoGrimoire.Core.maxLinks 15655357152369929304

MojoGrimoire.Core.System.asksDirectory 5623205950262230703

MojoGrimoire.Core.pipeRoom 6163484388247895808
```
