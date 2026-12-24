import VersoManual
import MojoGrimoire.Parse.Import
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of imports" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.moduleName MojoGrimoire.Parse.importedNames MojoGrimoire.Parse.importLine MojoGrimoire.Parse.importable
*Definition: imports.*

$$`\begin{array}{lcl}
\mathit{import} & ::= & \mathsf{from}~\mathit{module}~\mathsf{import}~\mathit{names}~\mathsf{newline} \\
\mathit{module} & ::= & x~(.~x)^* \\
\mathit{names} & ::= & x~(,~x)^* \mid (x~(,~x)^*~,^?)
\end{array}`

An import stands among the declarations of a file. It may name `Atomic` of the
module `std.atomic`, `Hasher`,
`Hashable` and `hash` of `std.hash`, `Dict`, `List`, `Optional` and `Set` of
`std.collections`, and `DictEntry` of `std.collections.dict`. `BinaryHeap`, `BitSet`, `Counter`,
`Deque` and `LinkedList` come from `std.collections` too, `Counter` with `CountTuple` also from its module `counter`,
and `Deque` from `deque`. `Variant`,
`StaticTuple`, `IndexList` and `Index` come from `std.utils`, or from its modules
`variant`, `static_tuple` and `index`.
`std.hash.hash`, `std.hash.hasher`, `std.collections.dict`, `std.collections.set` and
`std.collections.optional`, which declare all of these but `List`, may stand
for them. It may also name the functions of `std.math`, `std.testing`,
`std.bit`, `std.sys`, `std.os` and `std.time` that the section on types of the
library lists, the constants `pi`, `tau` and `e` of `std.math`, `bitcast`,
`pack_bits`, the owners of memory, `Layout`, `alloc`, `dealloc`, the pointers, such as
`OpaquePointer`, and the functions on memory of `std.memory`, the same and `unsafe_alloc` of
its inner modules, such as `std.memory.alloc`, the names of `std.ffi` that the section on C
functions lists, and the questions about the build of `std.sys`, which the
chapter on compile-time code describes. Those stand in inner modules of
`std.sys` too, `exit` in `std.sys.terminate`, `prefetch` in
`std.sys.intrinsics`, and `size_of` and `align_of` in `std.sys.info`. For files
and input it may name
`Path` of `std.pathlib`, `stdout`, `stderr` and `argv` of `std.sys`, `argv` of
`std.sys.arg`, the functions of `std.os` and `std.os.path` that the section on
changing files lists, and `SEEK_SET`, `SEEK_CUR` and `SEEK_END` of `std.os`. It
may name `reflect` of `std.reflection`, and `Reflected`, which is the same. A
program with any other import is one of several files, whose imports have more
forms and rules of their own.
:::

:::readable MojoGrimoire.Parse.importsOf MojoGrimoire.Parse.setCalls
*Rule: the scope of an import.* An imported name is known in the whole file,
also before the line that imports it. `Atomic`, `Hasher`, `DictEntry`, `Set` and the
names of `std.math`, `std.testing`, `std.bit`, `std.memory`, `std.ffi`,
`std.pathlib`, `std.sys`, `std.os`, `std.os.path` and `std.time` are known only in
a file that imports them, but for `alloc`, which a file may call without. The
other names above are known in every file, but for `Reflected`. A set literal
needs no import, and `Set(…)` without one is a call of an `unknownVariable`.
:::

:::readable MojoGrimoire.Parse.withUnknownTypes
*Rule: a library type without its import.* The name of a generic type that needs an
import, such as `Deque`, names nothing in a file that has neither the import
nor a declaration of its own of that name: `x: Deque` is `unknownVariable` there.
:::

:::readable MojoGrimoire.Parse.structNames
*Definition: names that a handler takes for a type.* After `except`, a name alone
is a type when a struct of the program, of the prelude or an imported `Set` has it.
:::

:::readable MojoGrimoire.Parse.mathConstants MojoGrimoire.Parse.withConstants MojoGrimoire.Parse.bindsName
*Rule: the constants of `std.math`.* `pi`, `tau` and `e` are floating-point
literals of $`\pi`, $`2\pi` and $`\mathrm{e}`, so they take the type that their
place asks for. A file that also gives such a name to a variable, a parameter
or a field reads it as that name.
:::

:::readable MojoGrimoire.Parse.withBuildImports
*Definition: the imported questions.* A program records the names of `std.sys`,
and `Reflected`, that it imports.
:::

:::readable MojoGrimoire.Parse.importedTwice
*Rule: no second declaration.* An import declares the names that it lists. A
struct, a trait or a function with the name of an import is a `duplicate`.
:::

```pins
MojoGrimoire.Parse.moduleName 545347457191048276

MojoGrimoire.Parse.importedNames 11512217280378091206

MojoGrimoire.Parse.importLine 4322857148484111931

MojoGrimoire.Parse.importable 1465341206579377032

MojoGrimoire.Parse.importsOf 16672648240080267133

MojoGrimoire.Parse.mathConstants 6100342056306381533

MojoGrimoire.Parse.withConstants 13405297056445485011

MojoGrimoire.Parse.bindsName 17323688455235609094

MojoGrimoire.Parse.importedTwice 1745131527304208445

MojoGrimoire.Parse.withBuildImports 3982451345451886558

MojoGrimoire.Parse.setCalls 8603009428230696015

MojoGrimoire.Parse.withUnknownTypes 2689351581520842078

MojoGrimoire.Parse.structNames 15497095894489452394
```
