import VersoManual
import MojoGrimoire.Core.Library
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types that Mojo itself describes" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.appliedName MojoGrimoire.Core.genericOf? MojoGrimoire.Core.libraryGenerics MojoGrimoire.Core.libraryArity MojoGrimoire.Core.libraryTakes MojoGrimoire.Core.isLibraryName MojoGrimoire.Core.hasherName MojoGrimoire.Core.defaultHasher MojoGrimoire.Core.hashBuilder MojoGrimoire.Core.writerName
*Definition: the types of dictionaries, sets, atomic values and hashers.* `Dict[K, V]` is the
type of dictionaries and `DictEntry[K, V]` that of their pairs, each with
two arguments (`libraryArity`). A dictionary, a set and a counter take one more, the type `DefaultHashBuilder[H]` of what
makes hashers of the type $`H` (`libraryTakes`). `Set[T]` is the type of sets and `Atomic[T]` that of atomic values. `Variant[T, U]`,
the type of variants, takes any number of types (`libraryTakes`). `StaticTuple[T, n]` and `IndexList[n]`
take the number of their elements, and the second the type of its numbers too. The types of the other collections take the type of their elements, and `BitSet[n]` a number.
`DictKeyError[K]` and `EmptyOptionalError[T]` are the types of the errors of a missing value.
`MaybeUninit[T]` is the type of a place that may hold no $`T`.
The types of iterators name the types of what they hold, one for `zip` any number but none.
The other kinds of types serve only the
making of a set, a search with `in` and the hash of a value, and no program can write their names. The type of the hashers
that a `__hash__` takes is one, which a program may import as `DefaultHasher`, and the type of a parameter that takes
any writer is another. A third, for a type $`T`, holds the two
functions that hash a $`T`. The name of each of these types is a text with
brackets, as for a type of tuples. The types of t-strings are named so too, with
the number of the t-string and the types of its parts in the brackets, which no program can write.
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

:::readable MojoGrimoire.Core.sharedOwner MojoGrimoire.Core.sharedCell MojoGrimoire.Core.isSharedOwner MojoGrimoire.Core.allocationOwner MojoGrimoire.Core.layoutOwner MojoGrimoire.Core.thinOwner MojoGrimoire.Core.managedOwner MojoGrimoire.Core.singleOwner MojoGrimoire.Core.maybeOwner MojoGrimoire.Core.ownsAlone MojoGrimoire.Core.ownsValue MojoGrimoire.Core.ownsMemory MojoGrimoire.Core.importedOwners
*Definition: the types of memory.* `ArcPointer[T]`, `OwnedPointer[T]`, `Allocation[T]`,
`ThinAllocation[T]`, `ManagedAllocation[T]`, `MaybeUninit[T]` and `Layout[T]` are types of the same kind, which a program must import from
`std.memory`, or from `std.memory.alloc` for `ManagedAllocation`. So is the type of what the owners of one value share, which no program can name.
:::

:::readable MojoGrimoire.Core.holdsAllocation MojoGrimoire.Core.givenAway
*Definition: values with memory of the program's own.* An `Allocation` or a
`ThinAllocation` has such
memory, and so does a list, an array or another type of the library that holds
one. Neither is `Deinitable`: a program must end it with `dealloc`
or `unsafe_leak`.
:::

:::readable MojoGrimoire.Core.functionName MojoGrimoire.Core.assertCall MojoGrimoire.Core.reprWriter MojoGrimoire.Core.libraryFunctions MojoGrimoire.Core.writingAdvice MojoGrimoire.Core.libraryHelpers MojoGrimoire.Core.reflectedMethods MojoGrimoire.Core.libraryFunction?
*Definition: the functions of the prelude.* `min`, `max`, `abs`, `round`,
`divmod`, `pow`, `swap`, `deinit`, `any`, `all`, `hex`, `bin`, `oct`, `repr`, `sort`,
`chr` and `index` are functions that a text in the language declares, once for each list of
types of their arguments. The name of such a declaration holds these types,
and no program can write it. The text of `sort` calls three functions that
no program can call: one that sorts a part of the list, one that compares
two elements, and one that exchanges them. Another turns the `flush` of a `print` into
an empty text, and one is the `prefetch` that announces a write. `x in (a, b)` looks for $`x` with a function of this kind. The methods of the reflected
operators of numbers, such as `__rsub__`, are declared so too. The statement `assert c, m` is a
call of a function of this kind too.
:::

:::readable MojoGrimoire.Core.crashReport
*Definition: a crash.* A program ends by a crash at a call of `abort` or
`breakpoint`, at a `debug_assert` that is on and fails, and after a critical
message of the logger. What the machine then reports has no meaning here.
:::

:::readable MojoGrimoire.Core.hiddenFileTypes MojoGrimoire.Core.hiddenFile?
*Definition: the hidden types of the library.* A program that uses `open` but does
not import `Path`, or that declares a type `Path` or `FileHandle` of its own,
is read with the library's type under a name that no program can write. So is one
that imports `Logger` but not `Level`, `source_location` but not
`SourceLocation`, `stat` but not `stat_result`, or that uses files but does not import
`IOError` or `IOErrorKind`. Such a type is still written with its name in the library.
The three types of file descriptors are hidden where a program does not name them. The type of what `print` writes to, that of `...` as a value and that of the times which `stat` gives are hidden in every program.
:::

:::readable MojoGrimoire.Core.listFunctions MojoGrimoire.Core.originFunctions MojoGrimoire.Core.searchFunction MojoGrimoire.Core.unmetCallee MojoGrimoire.Core.unmetMethod?
*Definition: the functions on lists.* The constructors, operators and
methods of a list that are made of its other methods are functions that a
text in the language declares too, once for each type of the elements. A
call of one whose elements lack what it needs has a name of its own, which
gives the error, and another name when the elements are of a type parameter
whose bounds do not give it. A sum, a product or a filled list of elements whose type names an
origin, such as views of a text, is a list of elements with the same origin. `x in t`, where
the tuple `t` holds such elements, looks for the value with a function of the same kind.
:::

:::readable MojoGrimoire.Core.toArrayName MojoGrimoire.Core.toArrayLength?
*Definition: a list that becomes an array.* The text of
`Array[T, n](fill=v)` fills a list and gives its `n` elements to the
array, with no move. The method that does so has a name that no program can
write.
:::

:::readable MojoGrimoire.Core.assertFunctions MojoGrimoire.Core.bitFunctions MojoGrimoire.Core.turnFunctions MojoGrimoire.Core.exitFunctions MojoGrimoire.Core.adviceFunctions MojoGrimoire.Core.environmentFunctions MojoGrimoire.Core.clockFunctions MojoGrimoire.Core.allocationFunctions MojoGrimoire.Core.iterationFunctions MojoGrimoire.Core.importedFunctions MojoGrimoire.Core.memoryFunctions MojoGrimoire.Core.layoutFunctions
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

:::readable MojoGrimoire.Core.bareAllocation MojoGrimoire.Core.stackFunctions MojoGrimoire.Core.fillingFunctions MojoGrimoire.Core.blockFunctions
*Definition: the functions on memory.* `unsafe_alloc` of `std.memory.alloc` gives
memory without an owner, and `unsafe_stack_allocation` of `std.memory` memory of the
function that runs. The others work on the values, or on the bytes, from a pointer on. A
program has each only when it imports it.
:::

:::readable MojoGrimoire.Core.atomicOperations MojoGrimoire.Core.pointedForm MojoGrimoire.Core.staticMark
*Definition: the operations of `Atomic`.* The call `Atomic[T].m(…)` of one of
these names runs a method of its own, whose first argument is a pointer or an
`Atomic`. The program cannot write the name of that method.
:::

:::readable MojoGrimoire.Core.orderedForm MojoGrimoire.Core.orderedForm?
*Definition: operations with an ordering.* An operation on an atomic value that names an ordering runs a method of its own,
whose name no program can write. Its first argument is the number of the
ordering. That of a `compare_exchange` has two, for a value that it exchanges and for one
that it does not.
:::

:::readable MojoGrimoire.Core.buildFunctions MojoGrimoire.Core.layoutQuestions MojoGrimoire.Core.registerBytes MojoGrimoire.Core.questionModule MojoGrimoire.Core.machineFunctions
*Definition: the names of `std.sys`.* A program that imports one of these names
gets a declaration of it. The first list asks about the build of the program, and
the second is the part of it that depends on how a type lies in memory. The last
runs instructions of the machine.
:::

:::readable MojoGrimoire.Core.lacking MojoGrimoire.Core.lackedTrait?
*Definition: a field that lacks a trait.* A struct that declares `Writable` or
`Hashable` without the method for it gets one that uses each of its fields. In
place of the use of a field whose type lacks the trait stands an operation that
only says so.
:::

```pins
MojoGrimoire.Core.writerName 5873381603276706545

MojoGrimoire.Core.allocationFunctions 3202307890462707762

MojoGrimoire.Core.sharedOwner 13355331676748593801

MojoGrimoire.Core.sharedCell 13183659370214309767

MojoGrimoire.Core.isSharedOwner 5546435579847496954

MojoGrimoire.Core.allocationOwner 8067863882414091260

MojoGrimoire.Core.layoutOwner 4892513132804461087

MojoGrimoire.Core.importedOwners 15433252400292453821

MojoGrimoire.Core.holdsAllocation 13309916142330368748

MojoGrimoire.Core.givenAway 7503648979187746099

MojoGrimoire.Core.memoryFunctions 8886345776948814665

MojoGrimoire.Core.appliedName 17271882989180540959

MojoGrimoire.Core.genericOf? 2268654049951151835

MojoGrimoire.Core.libraryGenerics 14387426736705503300

MojoGrimoire.Core.isLibraryName 15427637353460120028

MojoGrimoire.Core.hasherName 5916206096141227314

MojoGrimoire.Core.functionName 293329197587072482

MojoGrimoire.Core.libraryFunctions 9734851522574458767

MojoGrimoire.Core.libraryFunction? 12458694034851208515

MojoGrimoire.Core.libraryHelpers 12722233593791533847


MojoGrimoire.Core.assertFunctions 11500708095502669173

MojoGrimoire.Core.importedFunctions 4513854158836045328

MojoGrimoire.Core.libraryArity 11155486246883507168

MojoGrimoire.Core.layoutFunctions 10669106610835638716

MojoGrimoire.Core.buildFunctions 3297526655964589837

MojoGrimoire.Core.machineFunctions 2698753973557923797

MojoGrimoire.Core.listFunctions 14532402450194426563

MojoGrimoire.Core.unmetCallee 11416037869183455034

MojoGrimoire.Core.unmetMethod? 1544517118334691843

MojoGrimoire.Core.toArrayName 8006171911842678374

MojoGrimoire.Core.toArrayLength? 18328235065641151669

MojoGrimoire.Core.hiddenFileTypes 3607562393532644375

MojoGrimoire.Core.assertCall 16067737951693089794

MojoGrimoire.Core.bitFunctions 17851657688214610024

MojoGrimoire.Core.turnFunctions 13411443623894114098

MojoGrimoire.Core.reprWriter 12988860566352043611

MojoGrimoire.Core.lacking 10192525403354357447

MojoGrimoire.Core.lackedTrait? 3843376551735899079

MojoGrimoire.Core.defaultHasher 9786643042985339266

MojoGrimoire.Core.neverName 7922401424129063922

MojoGrimoire.Core.exitFunctions 12784107724853559328

MojoGrimoire.Core.environmentFunctions 4721056029018407674

MojoGrimoire.Core.clockFunctions 13843615247964427736

MojoGrimoire.Core.adviceFunctions 1607128552720472008

MojoGrimoire.Core.atomicOperations 13395633593276958654

MojoGrimoire.Core.pointedForm 13107164597756899862

MojoGrimoire.Core.staticMark 13492627046145836087

MojoGrimoire.Core.layoutQuestions 14915739640497099312

MojoGrimoire.Core.registerBytes 3140545889290838543

MojoGrimoire.Core.questionModule 11372929149219478658

MojoGrimoire.Core.foreverName 13227930079751813190

MojoGrimoire.Core.hiddenStmt 15885527816665204288

MojoGrimoire.Core.hiddenBlock 4123545880009431601

MojoGrimoire.Core.isTest 10894566438596775665

MojoGrimoire.Core.isElif 14162504190089326645

MojoGrimoire.Core.thinOwner 8576997063546691096

MojoGrimoire.Core.singleOwner 8824406066997551446

MojoGrimoire.Core.ownsAlone 11468374525822967043

MojoGrimoire.Core.ownsValue 4388404102491554293

MojoGrimoire.Core.ownsMemory 12692212571509315788

MojoGrimoire.Core.bareAllocation 18439269709784587390

MojoGrimoire.Core.stackFunctions 17642238823901139525

MojoGrimoire.Core.fillingFunctions 15696511109077855844

MojoGrimoire.Core.blockFunctions 17430832341381786754

MojoGrimoire.Core.libraryTakes 2874952753444956559

MojoGrimoire.Core.orderedForm 2970131445786515002

MojoGrimoire.Core.orderedForm? 12348010419780051706

MojoGrimoire.Core.crashReport 6986266872778612960

MojoGrimoire.Core.iterationFunctions 6323366109861720721

MojoGrimoire.Core.hiddenFile? 10387431718742942482

MojoGrimoire.Core.maybeOwner 13912592389651231588

MojoGrimoire.Core.reflectedMethods 12345523177287171409

MojoGrimoire.Core.originFunctions 4194663067281703521

MojoGrimoire.Core.searchFunction 10164430988654751253

MojoGrimoire.Core.writingAdvice 17917598179560530087

MojoGrimoire.Core.hashBuilder 5414527761537629915

MojoGrimoire.Core.managedOwner 17742017876597171319
```
