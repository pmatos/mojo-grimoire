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
:::

:::readable MojoGrimoire.Parse.stopSource
*Definition: `StopIteration`.* The error of an iterator that has nothing left is a
struct with no fields, passed in registers, that is written as its name. It is known
everywhere, and a program may declare the name itself.
:::

:::readable MojoGrimoire.Parse.conventionSource MojoGrimoire.Parse.namesConvention
*Definition: `CallingConvention`.* The type of what a function says in `abi("C")`. The
literals `"C"` and `"mojo"` convert to it. A number does not: with
`var x: CallingConvention`, the value `1` is `typeMismatch`. `CallingConvention()` is
`noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.pathSource
*Rule: `Path`.* A path is its text, and a `String`, a view of one or a literal
converts to one. Paths compare, order and hash as their texts do, and an empty one is
false. `p / q` and `p.joinpath(q)` put one `/` between the two texts, unless the
first ends with one. `p /= q` takes a text and no path. `expanduser` puts the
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
`IOErrorKind`. A program that calls `next` has `StopIteration` too. The names mean the
same in the value of a constant.
:::

:::readable MojoGrimoire.Parse.unmodelledFileMember
*Definition: members outside the subset.* These are the members of a path that
give views of its parts, those of a file that write bytes, and the fields of what
`stat` gives that tell the time, the owner or the disk.
:::

```pins
MojoGrimoire.Parse.stackTraceSource 827338545439351581

MojoGrimoire.Parse.handleSource 18086178568923713120

MojoGrimoire.Parse.openSource 12188989998018804260

MojoGrimoire.Parse.pathSource 7497422930854992846

MojoGrimoire.Parse.inputSource 4286310652506799905

MojoGrimoire.Parse.argumentsSource 8668629866684222339

MojoGrimoire.Parse.argumentsVar 11240663950567346266

MojoGrimoire.Parse.bindArguments 5374312004788507985

MojoGrimoire.Parse.whenceNames 8721866601926720915

MojoGrimoire.Parse.bindWhence 5759409680395468435

MojoGrimoire.Parse.callsName 12615211201118067544

MojoGrimoire.Parse.withDeclarations 13068916490100386024

MojoGrimoire.Parse.inputLibrary 2021499806099382709

MojoGrimoire.Parse.withInput 3293039553002234616

MojoGrimoire.Parse.unmodelledFileMember 11822244789277440007

MojoGrimoire.Parse.mapConstants 7701408871155203000

MojoGrimoire.Parse.stopSource 1630476891791643320

MojoGrimoire.Parse.conventionSource 479207159894542928

MojoGrimoire.Parse.namesConvention 10338487754003483647
```
