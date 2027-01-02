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
names it. It stands for a device, one of the two outputs, a file, a directory or one end of
a pipe, and it holds
what the program may do with it and a position, the index of the next byte to
read or write. It also says whether another program that takes the place of this one gets it.
Two descriptors that come from opening one file twice have a position each. A copy of a
descriptor shares the position and what the program may do. All descriptors of standard
input have the same position. What the program prints is no part of its surroundings. The texts of
the standard error output are kept with them. The first bytes of a
character that the program writes to one of these two are kept until the others
come. The state of the
random numbers that the program shares is kept here too, and so are what the C
library keeps, such as the number of its last error, the order in which the
threads of the program take turns, and what becomes of a data race. The value that `LD_LIBRARY_PATH` had at the
start is kept, because a change of it has no effect on the libraries that are found.
:::

:::readable MojoGrimoire.Core.standardStreams
*Definition: the open files at the start.* The number 0 stands for standard input, 1 for what the program prints,
and 2 for the standard error output. These numbers have no other meaning: a program that closes 1 and then opens a
file gets the number 1 for that file, and prints to it from then on.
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

:::readable MojoGrimoire.Core.Entry MojoGrimoire.Core.System.standardInput MojoGrimoire.Core.System.entry MojoGrimoire.Core.System.start MojoGrimoire.Core.System.walk MojoGrimoire.Core.System.follow MojoGrimoire.Core.maxLinks MojoGrimoire.Core.System.resolve MojoGrimoire.Core.System.find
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
program starts. `/dev/stdin` names what has the number 0 now, if anything has it.
:::

:::readable MojoGrimoire.Core.System.makeDirectories MojoGrimoire.Core.System.makeDirectories.go
*Definition: making directories.* This makes the directory that a path names,
with every directory missing on the way to it, and stops at the first that it
cannot make.
:::

```pins
MojoGrimoire.Core.System 14546421996710004518

MojoGrimoire.Core.OpenFile 17602245630275426443

MojoGrimoire.Core.OpenMode 10112141749584268712

MojoGrimoire.Core.Answer 13096176901483341445

MojoGrimoire.Core.FileError 8051148197049358835

MojoGrimoire.Core.FileError.number 16632581243796216134

MojoGrimoire.Core.variableName 14642899392740292543

MojoGrimoire.Core.System.variable? 16265508316040175229

MojoGrimoire.Core.System.setVariable 4718084357759250806

MojoGrimoire.Core.System.unsetVariable 2931959407779354436

MojoGrimoire.Core.Entry 9077549478008522538

MojoGrimoire.Core.System.entry 10791104975915389873

MojoGrimoire.Core.System.follow 9064855992266055940

MojoGrimoire.Core.System.resolve 1708185190400424375

MojoGrimoire.Core.System.find 12404386830352039778

MojoGrimoire.Core.System.makeDirectories 17813829441193257268

MojoGrimoire.Core.System.makeDirectories.go 16801339735623138325

MojoGrimoire.Core.clockStep 1240302353896070995

MojoGrimoire.Core.System.readClock 15240905969291956142

MojoGrimoire.Core.System.wait 9201655664747164054

MojoGrimoire.Core.instMonadAnswer 6998031804836495637

MojoGrimoire.Core.System.start 3387441170080129676

MojoGrimoire.Core.System.walk 3138213981055231528

MojoGrimoire.Core.maxLinks 15655357152369929304

MojoGrimoire.Core.standardStreams 1672412675999617510

MojoGrimoire.Core.System.standardInput 4972933044175680168
```
