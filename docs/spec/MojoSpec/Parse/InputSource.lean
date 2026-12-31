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
  raises. The other operations raise an `IOError` when they fail.

A handle conforms to `Writer`, so a function that takes any writer can write to
a file. It has no `__iter__`: a `for` over a file is a `missingMethod`.
:::

:::readable MojoGrimoire.Parse.handleBytesSource MojoGrimoire.Parse.handleBufferSource MojoGrimoire.Parse.pathBytesSource
*Rule: bytes.* `f.write_bytes(b)` and `f.write_all(b)` write the bytes of the view `b`, to
which a list converts, and a text does not. When the file is not open for writing,
`write_all` raises an `IOError`, while `write_bytes` and `write_string` end the program with
a report, which is outside the subset. `f.read(buffer)` fills a view of bytes that can change, from its start, and gives how
many bytes there were: 0 at the end of the file. `p.write_bytes(b)` makes `b` the bytes of the
file at the path `p`. Only a view of bytes is taken here, and one of other numbers is not.
:::

:::readable MojoGrimoire.Parse.stopSource
*Definition: `StopIteration`.* The error of an iterator that has nothing left is a
struct with no fields, passed in registers, that is written as its name. It is known
everywhere, and a program may declare the name itself.
:::

:::readable MojoGrimoire.Parse.pathSource
*Rule: `Path`.* A path is its text, and a `String`, a view of one or a literal
converts to one. Paths compare, order and hash as their texts do, and an empty one is
false. `p / q` and `p.joinpath(q)` put one `/` between the two texts, unless the
first ends with one. `p / q` also takes a view of a text. `p /= q` takes a text and no
path. A path is a `PathLike` in a file that imports that trait. `expanduser` puts the
home directory in the place of a `~`, `Path.home()` is the home directory, and
`Path.devnull()` is `/dev/null`. `exists`, `is_file` and
`is_dir` ask what the path leads to, and `listdir` gives the names in it.
`read_text`, `read_bytes` and `write_text` open the file, do their work and
close it, and the errors of the first two name the path.
:::

:::readable MojoGrimoire.Parse.inputSource
*Rule: `input`.* `input(prompt)` prints the prompt with nothing after it and
gives the next line of standard input. The prompt is empty when it is left out.
:::

:::readable MojoGrimoire.Parse.stackTraceSource
*Rule: stack traces.* `e.get_stack_trace()` of an error `e` is an optional text
of the calls that were running where `e` was raised. It is `None`: a run records
them only when a variable of its environment asks for it.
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
own. One that imports `Logger` has the type of `stdout`, which a logger holds.
`Path` stays unknown in a program that does not import it. The library's
functions then use the type by a name that no program can write, and so for `IOError` and
`IOErrorKind`. With `OwnedDLHandle` comes the trait `PathLike` of what names a library, which a program
that does not import it cannot name either. A program that calls `next` has `StopIteration` too. The names mean the
same in the value of a constant.
:::

:::readable MojoGrimoire.Parse.unmodelledFileMember
*Definition: members outside the subset.* These are the number that the system knows an open file by, and the fields of what
`stat` gives that belong to the disk.
:::

:::readable MojoGrimoire.Parse.withoutImports MojoGrimoire.Parse.namesUncalled
*Rule: names without a call.* A name stands for a function as a value where no arguments follow it. A
member of that name, a declaration and an import are no use of the function.
:::

```pins
MojoGrimoire.Parse.stackTraceSource 827338545439351581

MojoGrimoire.Parse.handleSource 889803363269953075

MojoGrimoire.Parse.openSource 12188989998018804260

MojoGrimoire.Parse.pathSource 4039807986320997602

MojoGrimoire.Parse.inputSource 4286310652506799905

MojoGrimoire.Parse.argumentsSource 8668629866684222339

MojoGrimoire.Parse.argumentsVar 11240663950567346266

MojoGrimoire.Parse.bindArguments 5374312004788507985

MojoGrimoire.Parse.whenceNames 8721866601926720915

MojoGrimoire.Parse.bindWhence 5759409680395468435

MojoGrimoire.Parse.callsName 12615211201118067544

MojoGrimoire.Parse.withDeclarations 10395390793109570839

MojoGrimoire.Parse.inputLibrary 16985515339953390574

MojoGrimoire.Parse.withInput 11232222982224940647

MojoGrimoire.Parse.unmodelledFileMember 14191533804315579914

MojoGrimoire.Parse.mapConstants 7701408871155203000

MojoGrimoire.Parse.stopSource 6013400071341761769

MojoGrimoire.Parse.handleBytesSource 8918950497559132495

MojoGrimoire.Parse.handleBufferSource 2712482247892383109

MojoGrimoire.Parse.pathBytesSource 6958483043732136413

MojoGrimoire.Parse.withoutImports 17349281988213930632

MojoGrimoire.Parse.namesUncalled 14327584151796970796
```
