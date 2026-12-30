import VersoManual
import MojoGrimoire.Parse.HandleSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.HandleSource` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The type of an open file: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.handleSource
*Rule: `FileHandle`.* A handle owns an open file. It can be moved but not copied. The file closes when the value
dies, or by `f^.close()`, which consumes it and raises an `IOError` if the file was closed before. In a `with`, the handle itself is what the block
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

:::readable MojoGrimoire.Parse.handleBytesSource MojoGrimoire.Parse.handleBufferSource
*Rule: bytes.* `f.write_bytes(b)` and `f.write_all(b)` write the bytes of the view `b`, to
which a list converts, and a text does not. `f.write_once(b)` writes them too and gives how many it wrote. When the file is not open for writing,
the last two raise an `IOError`, while `write_bytes` and `write_string` end the program with
a report, which is outside the subset. `f.read(buffer)` fills a view of bytes that can change, from its start, and gives how
many bytes there were: 0 at the end of the file. Only a view of bytes is taken here, and one of other numbers is not.
:::

:::readable MojoGrimoire.Parse.handleNumberSource MojoGrimoire.Parse.handleWith
*Definition: the number of a handle.* `f._get_raw_fd()` gives the number of the file, and `f._fd` is its owner. The handle
closes the file, whatever the program does with the number.
:::

```pins
MojoGrimoire.Parse.handleSource 7258759612970291658

MojoGrimoire.Parse.handleBytesSource 14480469422212955268

MojoGrimoire.Parse.handleBufferSource 2712482247892383109

MojoGrimoire.Parse.handleNumberSource 4151499073586791180

MojoGrimoire.Parse.handleWith 7069090867886959727
```
