import VersoManual
import MojoGrimoire.Parse.Import
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of imports" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.moduleName MojoGrimoire.Parse.importedNames MojoGrimoire.Parse.importLine MojoGrimoire.Parse.importable MojoGrimoire.Parse.modelled MojoGrimoire.Parse.memoryOwn
*Definition: imports.*

$$`\begin{array}{lcl}
\mathit{import} & ::= & \mathsf{from}~\mathit{module}~\mathsf{import}~\mathit{names}~\mathsf{newline} \\
\mathit{module} & ::= & x~(.~x)^* \\
\mathit{names} & ::= & x~(,~x)^* \mid (x~(,~x)^*~,^?)
\end{array}`

An import stands among the declarations of a file. It may name `Atomic`, `Ordering`
and `fence` of the module `std.atomic`, `Hasher`, `DefaultHasher`, `DefaultHashBuilder`,
`Hashable` and `hash` of `std.hash`, `Dict`, `List`, `Optional` and `Set` of
`std.collections`, and `DictEntry`, `DictKeyError` and `EmptyDictError` of `std.collections.dict`, and
`EmptyOptionalError` of `std.collections.optional`. `BinaryHeap`, `BitSet`, `Counter`,
`Deque`, `LinkedList` and `StringDict` come from `std.collections` too, `Counter` with `CountTuple` also from its module `counter`,
and `Deque` from `deque`. `Variant`,
`StaticTuple`, `IndexList` and `Index` come from `std.utils`, or from its modules
`variant`, `static_tuple` and `index`.
`std.hash.hash`, `std.hash.hasher`, `std.collections.dict`, `std.collections.set` and
`std.collections.optional`, which declare all of these but `List`, may stand
for them. It may also name the functions of `std.math`, `std.testing`,
`std.bit`, `std.itertools`, `std.sys`, `std.os` and `std.time` that the section on types of the
library lists, the constants `pi`, `tau` and `e` of `std.math`, `log2e` of `std.math.constants`, `bitcast`,
`pack_bits`, the owners of memory, `MaybeUninit`, `Layout`, `alloc`, `dealloc`, the pointers, such as
`OpaquePointer`, and the functions on memory of `std.memory`, the same and `unsafe_alloc` of
its inner modules, such as `std.memory.alloc`, `vectorize` of `std.algorithm` and of
`std.algorithm.functional`, the test suites and `assert_raises` of `std.testing`,
`PropTest`, `PropTestConfig`, `Rng` and `Strategy` of `std.testing.prop`, the
functions of `std.benchmark` that hold a value back or measure a function, the names of `std.ffi` that the section on C
functions lists, and the questions about the build of `std.sys`, which the
chapter on compile-time code describes. Those stand in inner modules of
`std.sys` too, `exit` in `std.sys.terminate`, `prefetch` in
`std.sys.intrinsics`, `size_of` and `align_of` in `std.sys.info`, and the names
for tests and for values held back in `std.testing.suite` and
`std.benchmark.compiler`, and those that measure a function in
`std.benchmark.benchmark` and `std.benchmark.bencher`. It may name `ComplexSIMD`, `ComplexScalar`,
`ComplexFloat32`, `ComplexFloat64` and `abs` of `std.complex` or `std.complex.complex`. For files
and input it may name `IOError`, `IOErrorKind` and `FileDescriptor` of `std.io`, the constants of `std.io.file`,
`Pipe` of `std.os`,
`Path` of `std.pathlib`, `stdout`, `stderr`, `stdin` and `argv` of `std.sys`, `argv` of
`std.sys.arg`, the functions of `std.os` and `std.os.path` that the sections on
changing files and on links list, `cwd` of `std.pathlib`, the names of `std.stat`
and `std.tempfile` of the latter section, and `SEEK_SET`, `SEEK_CUR` and `SEEK_END` of `std.os`. It
may name `reflect` of `std.reflection`, and `Reflected`, which is the same. The
small functions of the library have their modules in a section of the chapter on
functions of the library. Each of these names, and each name that every file has, may
also come from any other module of the library that has it, as the tables of the
next two sections tell: `Int` from `std.simd`, or `sqrt` from
`std.math.math`. A
program with any other import is one of several files, whose imports have more
forms and rules of their own.
:::

:::readable MojoGrimoire.Parse.importsOf MojoGrimoire.Parse.setCalls
*Rule: the scope of an import.* An imported name is known in the whole file,
also before the line that imports it. `Atomic`, `Hasher`, `DictEntry`, `Set` and the
names of `std.math`, `std.testing`, `std.benchmark`, `std.itertools`, `std.algorithm`,
`std.bit`, `std.memory`, `std.ffi`,
`std.pathlib`, `std.sys`, `std.os`, `std.os.path` and `std.time` are known only in
a file that imports them, but for `alloc`, which a file may call without. The
other names above are known in every file, but for `Reflected`. A set literal
needs no import, and `Set(…)` without one is a call of an `unknownVariable`.
:::

:::readable MojoGrimoire.Parse.withUnknownTypes
*Rule: a library type without its import.* The name of a generic type that needs an
import, such as `Deque`, names nothing in a file that has neither the import
nor a declaration of its own of that name: `x: Deque` is `unknownVariable` there,
and so is `Deque.x`.
:::

:::readable MojoGrimoire.Parse.structNames
*Definition: names that a handler takes for a type.* After `except`, a name alone
is a type when a struct of the program or of the prelude has it, or an imported struct
of the library, also under the new name that `import X as Y` gives.
:::

:::readable MojoGrimoire.Parse.literalName? MojoGrimoire.Parse.namesNoTraits
*Definition: names of a file that are no traits.* These are the names of its structs and functions,
and of its constants whose value is a literal.
:::

:::readable MojoGrimoire.Parse.mathConstants MojoGrimoire.Parse.writtenConstants MojoGrimoire.Parse.withConstants MojoGrimoire.Parse.declaredOutside MojoGrimoire.Parse.boundConstants MojoGrimoire.Parse.bindsName
*Rule: the constants of the library.* `pi`, `tau` and `e` are floating-point
literals of $`\pi`, $`2\pi` and $`\mathrm{e}`, so they take the type that their
place asks for. So is `log2e` of `std.math.constants`, the logarithm of $`\mathrm{e}` to the base 2, which `std.math` does not have. Those of `std.io.file` and `std.stat` stand for the values that the section on the constants of files
gives. No constant can change. A file that also gives such a name to a variable, a parameter
or a field declares the constant as one of its own, which the other name hides. A constant or a method of a struct hides it
only as a member of that struct, and one inside a function only in that function, also when the function stands on one line. A declaration of the name for the whole file is a `duplicate`.
:::

:::readable MojoGrimoire.Parse.namesLevels MojoGrimoire.Parse.computesLevel MojoGrimoire.Parse.withBuildImports
*Definition: the imported declarations.* A program records the names that it
imports of `std.sys`, `Reflected` and `reflect_fn`, and those of small functions of the library,
of test suites, of measurements and of the functions that hold a value back,
and has a declaration of each. A call of
`debug_assert` or `breakpoint` needs no import, nor do the types `InlineLevel` and `CallingConvention`, and an import
of one of the two functions without a call has no effect.
:::

:::readable MojoGrimoire.Parse.namedTypes
*Rule: small types that every file has.* `AddressSpace`, `CallingConvention`
and `OriginSet` need no import.
:::

:::readable MojoGrimoire.Parse.importedTwice
*Rule: no second declaration.* An import declares the names that it lists. A
struct, a trait or a function with the name of an import is a `duplicate`.
:::

:::readable MojoGrimoire.Parse.memberGenerics
*Definition: an imported generic type by its name alone.* A file that imports `Set` may name a
member of it without its parameters, `Set.x`, as one may of a generic type that needs no
import.
:::

:::readable MojoGrimoire.Parse.opaqueImports
*Definition: pointers of C.* A program keeps all of `OpaquePointer`, `MutOpaquePointer` and
`ImmOpaquePointer` when the file imports one, because its text says of each such type what it may do.
:::

```pins
MojoGrimoire.Parse.boundConstants 4992725321516621263

MojoGrimoire.Parse.moduleName 545347457191048276

MojoGrimoire.Parse.importedNames 11512217280378091206

MojoGrimoire.Parse.importLine 4322857148484111931

MojoGrimoire.Parse.importable 6329985817188108794

MojoGrimoire.Parse.importsOf 16672648240080267133

MojoGrimoire.Parse.mathConstants 6100342056306381533

MojoGrimoire.Parse.withConstants 16777230541204142674

MojoGrimoire.Parse.bindsName 17323688455235609094

MojoGrimoire.Parse.importedTwice 1745131527304208445

MojoGrimoire.Parse.withBuildImports 17276118153203530300

MojoGrimoire.Parse.setCalls 8603009428230696015

MojoGrimoire.Parse.modelled 17786459332097199102

MojoGrimoire.Parse.memoryOwn 1829562043275103188

MojoGrimoire.Parse.withUnknownTypes 2635651113912776581

MojoGrimoire.Parse.structNames 18063647105917216252

MojoGrimoire.Parse.namedTypes 13617616068694628683

MojoGrimoire.Parse.computesLevel 4120895798242228585

MojoGrimoire.Parse.namesLevels 8877634617384136104

MojoGrimoire.Parse.memberGenerics 16845549266309967717

MojoGrimoire.Parse.literalName? 15797598708261011805

MojoGrimoire.Parse.namesNoTraits 7311443093159088134

MojoGrimoire.Parse.opaqueImports 12333020448051110341

MojoGrimoire.Parse.writtenConstants 15032011870767888843

MojoGrimoire.Parse.declaredOutside 4788520424031379284
```
