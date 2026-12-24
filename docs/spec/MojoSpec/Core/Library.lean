import VersoManual
import MojoGrimoire.Core.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that Mojo itself describes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.appliedName MojoGrimoire.Core.genericOf? MojoGrimoire.Core.libraryGenerics MojoGrimoire.Core.libraryArity MojoGrimoire.Core.isLibraryName MojoGrimoire.Core.hasherName
*Definition: the types of dictionaries, sets and hashers.* `Dict[K, V]` is the
type of dictionaries and `DictEntry[K, V]` that of their pairs, each with
two arguments (`libraryArity`). `Set[T]` is the type of sets. The other kinds of types serve only the
making of a set, a search with `in` and the hash of a value, and no program can write their names. The type of the hashers
that a `__hash__` takes is one. Another, for a type $`T`, holds the two
functions that hash a $`T`. The name of each of these types is a text with
brackets, as for a type of tuples.
:::

:::readable MojoGrimoire.Core.sharedOwner MojoGrimoire.Core.sharedCell MojoGrimoire.Core.isSharedOwner MojoGrimoire.Core.allocationOwner MojoGrimoire.Core.layoutOwner MojoGrimoire.Core.importedOwners
*Definition: the types of memory.* `ArcPointer[T]`, `Allocation[T]` and `Layout[T]`
are types of the same kind, which a program must import from `std.memory`. So
is the type of what the owners of one value share, which no program can name.
:::

:::readable MojoGrimoire.Core.holdsAllocation MojoGrimoire.Core.givenAway
*Rule: values that must be given away.* An `Allocation` cannot be destroyed, so
its end without `dealloc` or `unsafe_leak` is a `missingExplicitDestruction`. The
same holds for a list, an array or another type of the library that holds one.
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

:::readable MojoGrimoire.Core.mathFunctions MojoGrimoire.Core.assertFunctions MojoGrimoire.Core.bitFunctions MojoGrimoire.Core.turnFunctions MojoGrimoire.Core.allocationFunctions MojoGrimoire.Core.importedFunctions MojoGrimoire.Core.memoryFunctions MojoGrimoire.Core.layoutFunctions
*Definition: the functions that a program must import.* These functions of
the modules `std.math`, `std.testing` and `std.bit`, and `alloc` and `dealloc`
of `std.memory`, are declared by a text in the
same way. `bitcast` and `pack_bits` of `std.memory` are operations on
vectors. A program has them only when it imports them, and may otherwise
use their names for its own. The same holds for `size_of` and `align_of` of
`std.sys`, which have no text: they read the layout of a type.
:::

:::readable MojoGrimoire.Core.buildFunctions MojoGrimoire.Core.machineFunctions
*Definition: the names of `std.sys`.* A program that imports one of these names
gets a declaration of it. The first list asks about the build of the program.
The second runs instructions of the machine, which are outside this semantics.
:::

```pins
MojoGrimoire.Core.allocationFunctions 3202307890462707762

MojoGrimoire.Core.sharedOwner 13355331676748593801

MojoGrimoire.Core.sharedCell 13183659370214309767

MojoGrimoire.Core.isSharedOwner 5546435579847496954

MojoGrimoire.Core.allocationOwner 8067863882414091260

MojoGrimoire.Core.layoutOwner 4892513132804461087

MojoGrimoire.Core.importedOwners 6952177396526681743

MojoGrimoire.Core.holdsAllocation 17636907340420072618

MojoGrimoire.Core.givenAway 8821763000015172781

MojoGrimoire.Core.memoryFunctions 8886345776948814665

MojoGrimoire.Core.appliedName 17271882989180540959

MojoGrimoire.Core.genericOf? 2268654049951151835

MojoGrimoire.Core.libraryGenerics 7396305903526174666

MojoGrimoire.Core.isLibraryName 11103902647568608896

MojoGrimoire.Core.hasherName 5916206096141227314

MojoGrimoire.Core.functionName 293329197587072482

MojoGrimoire.Core.libraryFunctions 16963145036136240091

MojoGrimoire.Core.libraryFunction? 9953143131870582195

MojoGrimoire.Core.libraryHelpers 9312160774152729725

MojoGrimoire.Core.mathFunctions 14738869062811582049

MojoGrimoire.Core.assertFunctions 11500708095502669173

MojoGrimoire.Core.importedFunctions 5962527766210820355

MojoGrimoire.Core.libraryArity 11155486246883507168

MojoGrimoire.Core.layoutFunctions 10669106610835638716

MojoGrimoire.Core.buildFunctions 5713101325181437345

MojoGrimoire.Core.machineFunctions 2698753973557923797

MojoGrimoire.Core.listFunctions 9116930797915943856

MojoGrimoire.Core.unmetCallee 11416037869183455034

MojoGrimoire.Core.unmetMethod? 1544517118334691843

MojoGrimoire.Core.toArrayName 8006171911842678374

MojoGrimoire.Core.toArrayLength? 18328235065641151669

MojoGrimoire.Core.hiddenFileTypes 3119052196891339484

MojoGrimoire.Core.assertCall 16067737951693089794

MojoGrimoire.Core.bitFunctions 17851657688214610024

MojoGrimoire.Core.turnFunctions 13411443623894114098
```
