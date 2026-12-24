import VersoManual
import MojoGrimoire.Core.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that Mojo itself describes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.appliedName MojoGrimoire.Core.genericOf? MojoGrimoire.Core.libraryGenerics MojoGrimoire.Core.libraryArity MojoGrimoire.Core.libraryTakes MojoGrimoire.Core.isLibraryName MojoGrimoire.Core.hasherName
*Definition: the types of dictionaries, sets and hashers.* `Dict[K, V]` is the
type of dictionaries and `DictEntry[K, V]` that of their pairs, each with
two arguments (`libraryArity`). `Set[T]` is the type of sets. `Variant[T, U]`,
the type of variants, takes any number of types but none (`libraryTakes`). `StaticTuple[T, n]` and `IndexList[n]`
take the number of their elements. The types of the other collections take the type of their elements, and `BitSet[n]` a number.
The other kinds of types serve only the
making of a set, a search with `in` and the hash of a value, and no program can write their names. The type of the hashers
that a `__hash__` takes is one. Another, for a type $`T`, holds the two
functions that hash a $`T`. The name of each of these types is a text with
brackets, as for a type of tuples. The types of t-strings are named so too, with
numbers in the brackets, which no program can write.
:::

:::readable MojoGrimoire.Core.functionName MojoGrimoire.Core.assertCall MojoGrimoire.Core.libraryFunctions MojoGrimoire.Core.libraryHelpers MojoGrimoire.Core.libraryFunction?
*Definition: the functions of the prelude.* `min`, `max`, `abs`, `round`,
`divmod`, `pow`, `swap`, `any`, `all`, `hex`, `bin`, `oct`, `repr`, `sort`
and `chr` are functions that a text in the language declares, once for each list of
types of their arguments. The name of such a declaration holds these types,
and no program can write it. The text of `sort` calls three functions that
no program can call: one that sorts a part of the list, one that compares
two elements, and one that exchanges them. The statement `assert c, m` is a
call of a function of this kind too.
:::

:::readable MojoGrimoire.Core.hiddenFileTypes
*Definition: the hidden types of files.* A program that uses `open` but does
not import `Path`, or that declares a type `Path` or `FileHandle` of its own,
is read with the library's type under a name that no program can write.
:::

:::readable MojoGrimoire.Core.listFunctions MojoGrimoire.Core.unmetCallee MojoGrimoire.Core.unmetMethod?
*Definition: the functions on lists.* The constructors, operators and
methods of a list that are made of its other methods are functions that a
text in the language declares too, once for each type of the elements. A
call of one whose elements lack what it needs has a name of its own, which
gives the error, and another name when the elements are of a type parameter
whose bounds do not give it.
:::

:::readable MojoGrimoire.Core.toArrayName MojoGrimoire.Core.toArrayLength?
*Definition: a list that becomes an array.* The text of
`Array[T, n](fill=v)` fills a list and gives its `n` elements to the
array, with no move. The method that does so has a name that no program can
write.
:::

:::readable MojoGrimoire.Core.mathFunctions MojoGrimoire.Core.assertFunctions MojoGrimoire.Core.bitFunctions MojoGrimoire.Core.turnFunctions MojoGrimoire.Core.importedFunctions MojoGrimoire.Core.memoryFunctions
*Definition: the functions that a program must import.* These functions of
the modules `std.math`, `std.testing` and `std.bit` are declared by a text in the
same way. `bitcast` and `pack_bits` of `std.memory` are operations on
vectors. A program has them only when it imports them, and may otherwise
use their names for its own.
:::

:::readable MojoGrimoire.Core.buildFunctions MojoGrimoire.Core.machineFunctions
*Definition: the names of `std.sys`.* A program that imports one of these names
gets a declaration of it. The first list asks about the build of the program.
The second runs instructions of the machine, which are outside this semantics.
:::

```pins

MojoGrimoire.Core.appliedName 17271882989180540959

MojoGrimoire.Core.genericOf? 2268654049951151835

MojoGrimoire.Core.libraryGenerics 18119546025129824150

MojoGrimoire.Core.isLibraryName 4439599815843161529

MojoGrimoire.Core.hasherName 5916206096141227314

MojoGrimoire.Core.functionName 293329197587072482

MojoGrimoire.Core.libraryFunctions 16963145036136240091

MojoGrimoire.Core.libraryFunction? 9953143131870582195

MojoGrimoire.Core.libraryHelpers 9075780682802940383

MojoGrimoire.Core.mathFunctions 14738869062811582049

MojoGrimoire.Core.assertFunctions 11500708095502669173

MojoGrimoire.Core.importedFunctions 7105408093979728223

MojoGrimoire.Core.memoryFunctions 8886345776948814665

MojoGrimoire.Core.libraryArity 11155486246883507168

MojoGrimoire.Core.buildFunctions 5713101325181437345

MojoGrimoire.Core.machineFunctions 2698753973557923797

MojoGrimoire.Core.listFunctions 13863737091576025597

MojoGrimoire.Core.unmetCallee 11416037869183455034

MojoGrimoire.Core.unmetMethod? 1544517118334691843

MojoGrimoire.Core.toArrayName 8006171911842678374

MojoGrimoire.Core.toArrayLength? 18328235065641151669

MojoGrimoire.Core.assertCall 16067737951693089794

MojoGrimoire.Core.bitFunctions 17851657688214610024

MojoGrimoire.Core.turnFunctions 13411443623894114098

MojoGrimoire.Core.hiddenFileTypes 1249634594843702852

MojoGrimoire.Core.libraryTakes 12623007816853997502
```
