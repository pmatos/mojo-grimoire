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

:::readable MojoGrimoire.Core.System MojoGrimoire.Core.FilePlace MojoGrimoire.Core.temporaryRoot MojoGrimoire.Core.deviceRoot MojoGrimoire.Core.devices MojoGrimoire.Core.OpenFile MojoGrimoire.Core.OpenTarget MojoGrimoire.Core.OpenMode
*Definition: the surroundings.* The files and the directories stand below the
directory where the program starts, each named by the way that leads to it, a
list of names. There is one other place for them, the directory for temporary
files, which is empty at first. Two *devices* stand in a directory of their own:
`/dev/null`, which has no bytes and keeps none, and `/dev/stdin`, which is standard
input. A file can have further names, and a *link* is a
name that holds a path. The *working directory* is the one that paths lead from.
An open file has a *descriptor*, a number, by which the program
names it. It stands for a device, a file or a directory, and it holds
what the program may do with it and a position, the index of the next byte to
read or write. Two descriptors of one file have a position each, and all of standard
input have the same one. The number 0
stands for standard input from the start. The number 1 stands for what the
program prints, which is no part of its surroundings. The number 2 stands for
the standard error output, whose texts are kept with them. The first bytes of a
character that the program writes to one of these two are kept until the others
come. The state of the
random numbers that the program shares is kept here too, and so are what the C
library keeps, such as the number of its last error, the order in which the
threads of the program take turns, and what becomes of a data race.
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

:::readable MojoGrimoire.Core.Entry MojoGrimoire.Core.outermost MojoGrimoire.Core.System.entry MojoGrimoire.Core.System.start MojoGrimoire.Core.System.start.blank MojoGrimoire.Core.System.walk MojoGrimoire.Core.System.follow MojoGrimoire.Core.maxLinks MojoGrimoire.Core.System.resolve MojoGrimoire.Core.System.find
*Definition: paths.* A path is a text, names with `/` between them. It is
followed from the working directory, one name after the other. An empty name
and `.` stay where they are, and `..` goes back by one. Every name but the last
must lead to a directory. At a link, the path that it holds is followed from the
directory of the link, and then the rest. More than 40 links are an error. An
operation says whether it wants the link itself when that is the last name. An
empty path leads nowhere. A path that starts with `/` must lead to one of the two
places where files can be, or to a device. Any other, and one that goes back from such a place, is
outside the subset.
:::

:::readable MojoGrimoire.Core.System.makeDirectories MojoGrimoire.Core.System.makeDirectories.go
*Definition: making directories.* This makes the directory that a path names,
with every directory missing on the way to it, and stops at the first that it
cannot make.
:::

:::readable MojoGrimoire.Core.System.freeDescriptor MojoGrimoire.Core.System.asksDirectory MojoGrimoire.Core.System.openFile MojoGrimoire.Core.System.closeFile
*Definition: opening and closing.* A file is opened with the lowest number
that is free. The program may ask that a missing file is made, though not the
directory that it stands in, and that the bytes of a file are dropped. A
directory can be opened only to read, and reading it is then an error. A path
that ends in `/` asks for a directory, so it cannot make a file, also when it is
the path of a link.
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
end, but not before the start. In `/dev/null` it is always 0. Standard input and
directories have no position that a program can set.
:::

:::readable MojoGrimoire.Core.overwrite MojoGrimoire.Core.System.write
*Definition: writing.* Bytes are written from the position on, over those that
are there and past the end of the file, and the position moves behind them. If
the position lies past the end, zeros fill the gap. A file opened to append
takes them at its end, wherever the position is. What is written to `/dev/null` is
gone.
:::

```pins
MojoGrimoire.Core.System 16023283625340219538

MojoGrimoire.Core.FilePlace 12546638905021881111

MojoGrimoire.Core.OpenFile 5852193909157002036

MojoGrimoire.Core.OpenTarget 3779598465045969083

MojoGrimoire.Core.OpenMode 5883807808255765782

MojoGrimoire.Core.Answer 13096176901483341445

MojoGrimoire.Core.FileError 13473651327547112789

MojoGrimoire.Core.FileError.number 6918056373163932577

MojoGrimoire.Core.variableName 14642899392740292543

MojoGrimoire.Core.System.variable? 16265508316040175229

MojoGrimoire.Core.System.setVariable 4718084357759250806

MojoGrimoire.Core.System.unsetVariable 2931959407779354436

MojoGrimoire.Core.Entry 9077549478008522538

MojoGrimoire.Core.System.entry 13299040885461767275

MojoGrimoire.Core.System.follow 9064855992266055940

MojoGrimoire.Core.System.resolve 1708185190400424375

MojoGrimoire.Core.System.find 12404386830352039778

MojoGrimoire.Core.System.makeDirectories 14279594791277230624

MojoGrimoire.Core.System.makeDirectories.go 4444660662602791813

MojoGrimoire.Core.System.freeDescriptor 3626690673922572674

MojoGrimoire.Core.System.openFile 16552080403317659725

MojoGrimoire.Core.System.closeFile 9548633369440385607

MojoGrimoire.Core.System.contents 8794676865780111659

MojoGrimoire.Core.System.moveTo 4744411398953285667

MojoGrimoire.Core.System.readWith 12950909040096233595

MojoGrimoire.Core.System.read 6955147194473486501

MojoGrimoire.Core.System.readLine 3806060170895293010

MojoGrimoire.Core.Whence 3905589458086774113

MojoGrimoire.Core.System.seek 6968647208695433277

MojoGrimoire.Core.overwrite 3912827730881489914

MojoGrimoire.Core.System.write 8933924803831874997

MojoGrimoire.Core.clockStep 1240302353896070995

MojoGrimoire.Core.System.readClock 15240905969291956142

MojoGrimoire.Core.System.wait 9201655664747164054

MojoGrimoire.Core.temporaryRoot 5212276138012812045

MojoGrimoire.Core.instMonadAnswer 6998031804836495637

MojoGrimoire.Core.outermost 14980978023995685177

MojoGrimoire.Core.System.start 1777966481018521945

MojoGrimoire.Core.System.walk 13137426628300220289

MojoGrimoire.Core.maxLinks 15655357152369929304

MojoGrimoire.Core.System.asksDirectory 5623205950262230703

MojoGrimoire.Core.deviceRoot 17876226920800052893

MojoGrimoire.Core.devices 12469102229683324479

MojoGrimoire.Core.System.start.blank 13828035306548873701
```
