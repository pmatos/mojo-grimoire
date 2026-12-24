import VersoManual
import MojoGrimoire.Core.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that Mojo itself describes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.appliedName MojoGrimoire.Core.genericOf? MojoGrimoire.Core.libraryGenerics MojoGrimoire.Core.libraryArity MojoGrimoire.Core.libraryTakes MojoGrimoire.Core.isLibraryName MojoGrimoire.Core.hasherName
*Definition: the types of dictionaries, sets, atomic values and hashers.* `Dict[K, V]` is the
type of dictionaries and `DictEntry[K, V]` that of their pairs, each with
two arguments (`libraryArity`). `Set[T]` is the type of sets and `Atomic[T]` that of atomic values. `Variant[T, U]`,
the type of variants, takes any number of types but none (`libraryTakes`). `StaticTuple[T, n]` and `IndexList[n]`
take the number of their elements. The types of the other collections take the type of their elements, and `BitSet[n]` a number.
The other kinds of types serve only the
making of a set, a search with `in` and the hash of a value, and no program can write their names. The type of the hashers
that a `__hash__` takes is one. Another, for a type $`T`, holds the two
functions that hash a $`T`. The name of each of these types is a text with
brackets, as for a type of tuples. The types of t-strings are named so too, with
numbers in the brackets, which no program can write.
:::

:::readable MojoGrimoire.Core.neverName MojoGrimoire.Core.foreverName
*Definition: the name of `Never`.* `Never` is the type of a call that does not
return. It has such a name too, so that a struct of the program that is called
`Never` is another type. The loop that follows such a call starts with a hidden
variable, whose name tells it from a loop of the program.
:::

:::readable MojoGrimoire.Core.hiddenStmt MojoGrimoire.Core.hiddenBlock MojoGrimoire.Core.isTest MojoGrimoire.Core.isElif
*Definition: an `elif`.* It is an `else` block with an `if` alone, but for the
hidden variables that the test of the `if` needs, as a chained comparison
does. An `if` alone in a block after `else:` has a `pass` after it, so it is
not one.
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

:::readable MojoGrimoire.Core.mathFunctions MojoGrimoire.Core.assertFunctions MojoGrimoire.Core.bitFunctions MojoGrimoire.Core.turnFunctions MojoGrimoire.Core.exitFunctions MojoGrimoire.Core.adviceFunctions MojoGrimoire.Core.environmentFunctions MojoGrimoire.Core.clockFunctions MojoGrimoire.Core.allocationFunctions MojoGrimoire.Core.iterationFunctions MojoGrimoire.Core.importedFunctions MojoGrimoire.Core.memoryFunctions MojoGrimoire.Core.layoutFunctions
*Definition: the functions that a program must import.* These functions of
the modules `std.math`, `std.testing`, `std.bit` and `std.sys`, and `alloc` and
`dealloc` of `std.memory`, are declared by a text in the same way. Those of
`std.os` on the environment and those of `std.time` on the clock are operations
on what surrounds the run. Those of `std.itertools` make iterators, which a loop
walks. `bitcast` and `pack_bits` of `std.memory` are
operations on vectors, and `size_of` and `align_of` of `std.sys` read the layout
of a type. A program has all of these only when it imports them, and may
otherwise use their names for its own.
:::

:::readable MojoGrimoire.Core.atomicOperations MojoGrimoire.Core.pointedForm MojoGrimoire.Core.staticMark
*Definition: the operations of `Atomic`.* The call `Atomic[T].m(…)` of one of
these names runs a method of its own, whose first argument is a pointer or an
`Atomic`. The program cannot write the name of that method.
:::

:::readable MojoGrimoire.Core.buildFunctions MojoGrimoire.Core.layoutQuestions MojoGrimoire.Core.registerBytes MojoGrimoire.Core.questionModule MojoGrimoire.Core.machineFunctions
*Definition: the names of `std.sys`.* A program that imports one of these names
gets a declaration of it. The first list asks about the build of the program, and
the second is the part of it that depends on how a type lies in memory. The last
runs instructions of the machine.
:::

:::readable MojoGrimoire.Core.suiteNames MojoGrimoire.Core.heldBackFunctions MojoGrimoire.Core.measuringNames MojoGrimoire.Core.benchNames MojoGrimoire.Core.benchmarkNames MojoGrimoire.Core.helperNames
*Definition: the names for tests and measurements.* These are the types of
`std.testing` that run tests and report on them, `assert_raises`, the
functions of `std.benchmark` that hold a value back, and `run` and `Bench` of
`std.benchmark` with the types that they use. A text in the language
declares each of them in a program that imports it.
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

MojoGrimoire.Core.libraryGenerics 14009881508335769254
MojoGrimoire.Core.isLibraryName 9134774204532716985

MojoGrimoire.Core.hasherName 5916206096141227314

MojoGrimoire.Core.functionName 293329197587072482

MojoGrimoire.Core.libraryFunctions 16963145036136240091

MojoGrimoire.Core.libraryFunction? 9953143131870582195

MojoGrimoire.Core.libraryHelpers 9075780682802940383

MojoGrimoire.Core.mathFunctions 14738869062811582049

MojoGrimoire.Core.assertFunctions 11500708095502669173

MojoGrimoire.Core.importedFunctions 8509619004484564280

MojoGrimoire.Core.libraryArity 11155486246883507168

MojoGrimoire.Core.buildFunctions 3297526655964589837

MojoGrimoire.Core.layoutFunctions 10669106610835638716

MojoGrimoire.Core.machineFunctions 2698753973557923797

MojoGrimoire.Core.listFunctions 13863737091576025597

MojoGrimoire.Core.unmetCallee 11416037869183455034

MojoGrimoire.Core.unmetMethod? 1544517118334691843

MojoGrimoire.Core.toArrayName 8006171911842678374

MojoGrimoire.Core.toArrayLength? 18328235065641151669

MojoGrimoire.Core.hiddenFileTypes 1249634594843702852
MojoGrimoire.Core.assertCall 16067737951693089794

MojoGrimoire.Core.bitFunctions 17851657688214610024

MojoGrimoire.Core.turnFunctions 13411443623894114098

MojoGrimoire.Core.layoutQuestions 14915739640497099312

MojoGrimoire.Core.registerBytes 3140545889290838543

MojoGrimoire.Core.questionModule 11372929149219478658

MojoGrimoire.Core.neverName 7922401424129063922

MojoGrimoire.Core.foreverName 13227930079751813190

MojoGrimoire.Core.hiddenStmt 15885527816665204288

MojoGrimoire.Core.hiddenBlock 4123545880009431601

MojoGrimoire.Core.isTest 10894566438596775665

MojoGrimoire.Core.isElif 14162504190089326645

MojoGrimoire.Core.exitFunctions 12784107724853559328
MojoGrimoire.Core.environmentFunctions 4721056029018407674
MojoGrimoire.Core.clockFunctions 13843615247964427736
MojoGrimoire.Core.adviceFunctions 1607128552720472008
MojoGrimoire.Core.atomicOperations 13395633593276958654
MojoGrimoire.Core.pointedForm 13107164597756899862
MojoGrimoire.Core.staticMark 13492627046145836087
MojoGrimoire.Core.libraryTakes 12623007816853997502

MojoGrimoire.Core.suiteNames 9376817049448738422

MojoGrimoire.Core.heldBackFunctions 13097653450866502685

MojoGrimoire.Core.helperNames 247800102771983521

MojoGrimoire.Core.iterationFunctions 6323366109861720721

MojoGrimoire.Core.measuringNames 1789461072712142969

MojoGrimoire.Core.benchNames 733767540138240621

MojoGrimoire.Core.benchmarkNames 5860060219854556419
```
