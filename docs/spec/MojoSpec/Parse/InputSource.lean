import VersoManual
import MojoGrimoire.Parse.InputSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Files, paths, input and arguments" =>

:::moduleDocs
:::

A program reads what surrounds it with the functions `open`, `input` and
`argv` and the types `FileHandle` and `Path`. `Path` must be imported from
`std.pathlib` and `argv` from `std.sys`. The other names are known everywhere,
and a program may declare them itself.

:::readable MojoGrimoire.Parse.handleSource MojoGrimoire.Parse.openSource
*Rule: `open` and `FileHandle`.* `open(path, mode)` gives a `FileHandle`, a value
that can be moved but not copied. The file closes when the value dies, or by
`f^.close()`, which consumes it. In a `with`, the handle itself is what the block
gets, so the file closes at the end of the block.

- `read()` gives the text from the position to the end, and `read(n)` at most
  `n` bytes of it. `read_bytes` gives the bytes as a `List[UInt8]`.
- `seek(offset, whence)` moves the position and gives it, counted from the
  start as a `UInt64`.
- `write` writes at the position. It needs a handle that can change, and never
  raises.
:::

:::readable MojoGrimoire.Parse.stopSource
*Definition: `StopIteration`.* The error of an iterator that has nothing left is a
struct with no fields, passed in registers, that is written as its name. It is known
everywhere, and a program may declare the name itself.
:::

:::readable MojoGrimoire.Parse.pathSource
*Rule: `Path`.* A path is its text, and a `String` or a literal converts to
one. Paths compare, order and hash as their texts do. `p / q` puts one `/`
between the two texts, unless the first ends with one. `exists`, `is_file` and
`is_dir` ask what the path leads to, and `listdir` gives the names in it.
`read_text`, `read_bytes` and `write_text` open the file, do their work and
close it, and the errors of the first two name the path.
:::

:::readable MojoGrimoire.Parse.inputSource
*Rule: `input`.* `input(prompt)` prints the prompt with nothing after it and
gives the next line of standard input. The prompt is empty when it is left out.
:::

:::readable MojoGrimoire.Parse.argumentsSource MojoGrimoire.Parse.argumentsVar MojoGrimoire.Parse.bindArguments
*Rule: `argv`.* `argv()` gives a view of the arguments that cannot change them.
The first is the name of the program. The list that the view shows lives as long
as the function that asks for it.
:::

:::readable MojoGrimoire.Parse.whenceNames MojoGrimoire.Parse.bindWhence
*Definition: names for the start of a move.* `SEEK_SET`, `SEEK_CUR` and
`SEEK_END` of `std.os` are the values 0, 1 and 2 of the type `UInt8`.
:::

:::readable MojoGrimoire.Parse.callsName MojoGrimoire.Parse.withDeclarations MojoGrimoire.Parse.mapConstants MojoGrimoire.Parse.inputLibrary MojoGrimoire.Parse.withInput
*Definition: the library's declarations.* A program that uses one of these names
and does not declare it is read with the declarations of the library after its
own. `Path` stays unknown in a program that does not import it. The library's
functions then use the type by a name that no program can write. The names mean the
same in the value of a constant.
:::

:::readable MojoGrimoire.Parse.unmodelledFileMember
*Definition: members outside the subset.* These are the members of a path that
ask for the time or the owner of a file or for the home directory, that give its
parts or take any number of them, and those that write bytes.
:::

```pins
MojoGrimoire.Parse.handleSource 11868658275169528535

MojoGrimoire.Parse.openSource 14608007806829039972

MojoGrimoire.Parse.pathSource 13095027083902110033

MojoGrimoire.Parse.inputSource 4286310652506799905

MojoGrimoire.Parse.argumentsSource 8668629866684222339

MojoGrimoire.Parse.argumentsVar 11240663950567346266

MojoGrimoire.Parse.bindArguments 3781651998923079472

MojoGrimoire.Parse.whenceNames 8721866601926720915

MojoGrimoire.Parse.bindWhence 5759409680395468435

MojoGrimoire.Parse.callsName 12615211201118067544

MojoGrimoire.Parse.withDeclarations 11923281425228961313

MojoGrimoire.Parse.inputLibrary 17287734450692489898

MojoGrimoire.Parse.withInput 11954964821506136854

MojoGrimoire.Parse.unmodelledFileMember 4059043979228814126

MojoGrimoire.Parse.mapConstants 7701408871155203000

MojoGrimoire.Parse.stopSource 1630476891791643320
```
