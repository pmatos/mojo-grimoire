import VersoManual
import MojoGrimoire.Parse.DescriptorSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.DescriptorSource` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "File descriptors and pipes: readable blocks" =>

:::moduleDocs
:::

The library has three types for the number of an open file. `RawFileDescriptor` is only the number.
`FileDescriptor` owns it, and `BorrowedFileDescriptor[o]` is a view of an owner with the origin `o`. None of them
has a text of its own.

:::readable MojoGrimoire.Parse.rawSource
*Rule: `RawFileDescriptor`.* It is a number, which can be copied, and nothing closes the file when it dies.
`RawFileDescriptor(n)` with a number below 0 ends the program, and `RawFileDescriptor(unsafe_unchecked_value=n)` takes
any number. One can be made of a `FileHandle` too, which stays the owner. A write never raises: what cannot be
written is lost. `read_bytes`, `close` and `fchdir` raise an `IOError` when they fail. A number is not checked before
it is used, so a number that was closed may by then name another file.
:::

:::readable MojoGrimoire.Parse.borrowedSource
*Rule: `BorrowedFileDescriptor`.* A `FileDescriptor` and a `FileHandle` convert to a view. The view keeps its owner
alive, so the file stays open as long as the view is used. `BorrowedFileDescriptor(unsafe_from_raw=r)` is made of
a number and refers to no owner. A view can write, but it cannot read or close.
:::

:::readable MojoGrimoire.Parse.ownedSource
*Rule: `FileDescriptor`.* An owner can be moved but not copied, and it cannot just die: the program ends it by
`f^.close()`, which closes the file, or by `f^.unsafe_into_raw()`, which gives its number and leaves the file open.
`FileDescriptor(unsafe_raw_fd=r)` takes a number over. `FileDescriptor(copy_borrowed=v)` makes a copy of what `v`
views, with a number of its own, at least 3.
:::

:::readable MojoGrimoire.Parse.pipeSource
*Rule: `Pipe`.* `Pipe()` makes a pipe and owns its two ends, each an optional number: `fd_in` to read from and
`fd_out` to write to. Both are closed when the pipe dies. `set_input_only` closes the end to write to, and
`set_output_only` the other. Then the method for an end that is gone raises an `Error`. A pipe can be read to its end only once
no end to write to is open.
:::

:::readable MojoGrimoire.Parse.nicheSource
*Rule: an optional number.* An `Optional[RawFileDescriptor]` made of the number -1 is `None`.
:::

:::readable MojoGrimoire.Parse.descriptorSources MojoGrimoire.Parse.outputTy
*Rule: `stdout`, `stderr` and `stdin`.* Each is a view of the number 1, 2 or 0, which nothing owns. So its origin is
`ImmStaticOrigin`. `write` needs a variable that holds a copy, since the names themselves cannot change. What a program writes to
`stderr` is no part of what it prints. If the program opens another file under the number 1, `stdout` is that file.
:::

:::readable MojoGrimoire.Parse.outputName MojoGrimoire.Parse.outputSource MojoGrimoire.Parse.inferredCalls
*Definition: what `print` writes to.* It is a view of an open file, and whether the `print` has `flush=True`. It is made of
a `BorrowedFileDescriptor`, or of what converts to one. A `RawFileDescriptor` does not.
:::

:::readable MojoGrimoire.Parse.descriptorMembers MojoGrimoire.Parse.givesKeyword MojoGrimoire.Parse.descriptorTexts
*Definition: which declarations a program has.* A program has the declaration of each of these types that it names or needs.
`FileDescriptor` and `Pipe` need an import. The fields `_value`, `_fd` and `_file_handle` and the methods `_raw` and
`_get_raw_fd` of these types can be used too.
:::

```pins
MojoGrimoire.Parse.rawSource 4524366471483428951

MojoGrimoire.Parse.borrowedSource 6749204386712876851

MojoGrimoire.Parse.ownedSource 1475725090032394669

MojoGrimoire.Parse.pipeSource 970334948107405241

MojoGrimoire.Parse.nicheSource 7239930464518868414

MojoGrimoire.Parse.descriptorSources 7907018017071944707

MojoGrimoire.Parse.outputTy 4235747062874057229

MojoGrimoire.Parse.outputName 5804380409465959573

MojoGrimoire.Parse.outputSource 12556357940044151408

MojoGrimoire.Parse.inferredCalls 3460345668074840538

MojoGrimoire.Parse.descriptorMembers 13076489940780146106

MojoGrimoire.Parse.givesKeyword 2939052903455397620

MojoGrimoire.Parse.descriptorTexts 1078469094232659622
```
