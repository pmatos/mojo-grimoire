import VersoManual
import MojoGrimoire.Core.Dynamic
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Libraries that a program opens: readable blocks" =>

:::moduleDocs
:::

A program can open a shared library by its name while it runs, and ask it for a function. This section
says which library a name leads to, and what the error is when there is none.

:::readable MojoGrimoire.Core.Library MojoGrimoire.Core.Library.number MojoGrimoire.Core.Library.ofNumber?
*Definition: a library.* There are three: the program itself, the math library and the C library. The
program stands for all that belongs to it: what it exports, and the two others. A word names an open
library, and 0 names the program too.
:::

:::readable MojoGrimoire.Core.isWordOf MojoGrimoire.Core.Library.has? MojoGrimoire.Core.runtimeStarts MojoGrimoire.Core.uptoZero
*Rule: whether a library has a name.* A name is looked for up to its first zero byte. The C library has
the names of its two tables. The math library has those and its own, and the program has all of them.
Mojo's own run-time library belongs to the program too, and this specification does not say which names
it has. So a name that starts as one of those does has no answer here for the program, but for the two
listed.
:::

:::readable MojoGrimoire.Core.Opening
*Definition: what an opening gives.* It gives a library or the reason why there is none. Where the
answer depends on the system, it has no meaning here.
:::

:::readable MojoGrimoire.Core.System.openLibrary
*Rule: opening by a name.* The first line that holds decides:

1. `flags` with a bit that is none of its own: the reason is `invalid mode parameter`.
2. `flags` with neither `RTLD.LAZY` nor `RTLD.NOW`: the reason is `invalid mode for dlopen(): Invalid argument`.
3. The empty path opens the program.
4. A path with a `/` is that of a file.
5. `libc.so.6` is the C library, and `libm.so.6` the math library.
6. A name without a `/` is looked for in the directories of `LD_LIBRARY_PATH`.
   A `$` in that variable has no meaning here.
7. `.` and `..` are directories, so the reason is `cannot read file data: Is a directory`, and the path in the
   message starts with `/usr/lib/`.
8. The name of another library that a system may have has no meaning here.
9. For any other name there is no library.

The message of the error starts with `dlopen failed: `, and has the path before the reason, but for the
first line of the list.
:::

:::readable MojoGrimoire.Core.systemLibraries MojoGrimoire.Core.runtimeLibraries
*Definition: further libraries.* These are libraries that many systems have, and those that come with
Mojo. A program that opens one has no meaning here.
:::

:::readable MojoGrimoire.Core.System.openAsLibrary MojoGrimoire.Core.System.leads MojoGrimoire.Core.longestName MojoGrimoire.Core.longestPath
*Rule: opening a file.* The path is followed as that of any file. A name of more than 255 bytes in it, or
a path of more than 4095, is an error of its own. A directory cannot be read. Then the first bytes of the
file decide. The user's own libraries have no meaning here.
:::

:::readable MojoGrimoire.Core.headerFault? MojoGrimoire.Core.noLibrary MojoGrimoire.Core.otherClass MojoGrimoire.Core.otherMachine
*Rule: the header of a library.* A library starts with 64 bytes that say what it is. The checks go from
the first of them to the last: the size of the file, the four bytes that all libraries start with, 64 bits, the order of
bytes, the versions, the kind of system, the machine and the kind of file. The first one that fails gives the
reason.
:::

:::readable MojoGrimoire.Core.System.libraryStarts MojoGrimoire.Core.System.searchLibrary
*Rule: `LD_LIBRARY_PATH`.* The variable of the environment lists directories, with `:` or `;` between
two of them, as it was when the program started. An empty one is the working directory. They are searched in turn, and the first file with the
name decides, also when it is no library. But the search goes on past a file for another machine or for
32 bits.
:::

:::readable MojoGrimoire.Core.withoutTokens MojoGrimoire.Core.System.openFileAsLibrary
*Rule: `$ORIGIN` and its like.* `$ORIGIN`, `$LIB` and `$PLATFORM` in a path, which may stand in braces,
are directories of the system's. Such a path leads to no library, unless one of the names that the
directory may have is there: then it has no meaning here.
:::

```pins
MojoGrimoire.Core.Library 10216871113134777138

MojoGrimoire.Core.Library.number 2071895219205065433

MojoGrimoire.Core.Library.ofNumber? 12523497648575589374

MojoGrimoire.Core.isWordOf 5886519241286080464

MojoGrimoire.Core.Library.has? 13018565647386418584

MojoGrimoire.Core.runtimeStarts 16601651290708621470

MojoGrimoire.Core.uptoZero 6696223709908610881

MojoGrimoire.Core.Opening 8319841165553929485

MojoGrimoire.Core.System.openLibrary 299116194445932548

MojoGrimoire.Core.systemLibraries 13204143798564835409

MojoGrimoire.Core.runtimeLibraries 8674020091559265093

MojoGrimoire.Core.System.openAsLibrary 18262554622240973097

MojoGrimoire.Core.System.leads 1373247874694307767

MojoGrimoire.Core.longestName 9539993212804256738

MojoGrimoire.Core.longestPath 9197415516967715708

MojoGrimoire.Core.headerFault? 15682132797027078554

MojoGrimoire.Core.noLibrary 1218882508965761957

MojoGrimoire.Core.otherClass 2751669446856934059

MojoGrimoire.Core.otherMachine 5009764087873177629

MojoGrimoire.Core.System.libraryStarts 12012368882964611805

MojoGrimoire.Core.System.searchLibrary 18385411498911547496

MojoGrimoire.Core.withoutTokens 16505190490336897892

MojoGrimoire.Core.System.openFileAsLibrary 6999796782811399359
```
