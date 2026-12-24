import VersoManual
import MojoGrimoire.Parse.TupleTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations of tuple types" =>

:::moduleDocs
:::

What a type of tuples declares follows from the types of its elements.

:::readable MojoGrimoire.Parse.tupleDecl MojoGrimoire.Parse.ordered
*Definition: the members of a type of tuples.* A tuple has a field for each
element, made in order. Its values are copied implicitly when those of
every element are, and only by `.copy()` when some element is copied only
so. One element that cannot be copied leaves the tuple without copies. A
tuple can be moved, and destroyed, when every element can. `__len__` gives the number of elements. A tuple
is written, compared for equality, ordered and hashed when all of its elements
are. It has a default value, and is passed in registers, when all of them have one or are so.
:::

:::readable MojoGrimoire.Parse.tuplePart MojoGrimoire.Parse.tupleComparison MojoGrimoire.Parse.tupleEquality MojoGrimoire.Parse.tupleOrder
*Rule: comparisons of tuples.* `==` and `!=` compare the elements in order
and stop at the first pair that differs. `<`, `<=`, `>` and `>=` are
lexicographic: the first pair of elements that differ decides, and tuples
without one are equal. Both tuples have the same type.
:::

:::readable MojoGrimoire.Parse.tupleWriter
*Rule: the text of a tuple.* A tuple is written as its elements between
parentheses, separated by a comma and a space. A tuple of one element has a
comma after it, `(7,)`, and the empty tuple is `()`. There is an empty piece
after the first parenthesis and another before what follows the last element.
:::

:::readable MojoGrimoire.Parse.structText MojoGrimoire.Parse.argumentText
*Rule: the names of tuples, optional values and structs.* An optional value
is `Optional[T]`. A tuple is `Tuple[T, U]` with the types of its elements, but
inside the name of another type it is `Tuple[<unprintable>, {}]`, and so for a
variant. An owner is `ArcPointer[T]` or `OwnedPointer[T]`, a character is `Codepoint`, and `Slice` is `Slice`.
A static tuple is `StaticTuple[T, 3]`, and a list of indices
`IndexList[3, int64]`. Inside another type, their number is written with its
type, `3 : SIMD[DType.int, 1]`. A struct of
the program has its own name, with the values of its parameters if it has any:
`Box[Int]` is `Box[SIMD[DType.int, 1]]`. Two types deep or more, that name
starts with the name of its file, as in `List[List[main.P]]` for a struct `P`
of the file `main.mojo`. The errors of an empty optional value and of a missing key
name a type as inside another: `EmptyOptionalError[SIMD[DType.int, 1]]`.
:::

:::readable MojoGrimoire.Parse.tableText MojoGrimoire.Parse.hashBuilderText
*Rule: the names of dictionaries and sets.* A dictionary is `Dict[K, V]` and a set
`Set[T, Hasher=H]`, where `H` is the name of the function that hashes the keys.
Inside the name of another type they are `Dict[K, V, H]` and `Set[T, H]`, where
`H` also says the module that declares it. Two types deep or more, so do `Dict` and
`Set` themselves.
:::

:::readable MojoGrimoire.Parse.undeclaredIn MojoGrimoire.Parse.elementTy MojoGrimoire.Parse.Ty.withTuples MojoGrimoire.Parse.FnParams.withTuples MojoGrimoire.Parse.staticCall MojoGrimoire.Parse.FunDecl.withTuples MojoGrimoire.Parse.namesTuples MojoGrimoire.Parse.appliedArguments
*Rule: a written type of tuples.* `Tuple[A, B]` names a type of tuples when
each argument is a type of the prelude or of the program. Among them are
other types of tuples and `None`, which stands here for the type of the
value `None`. A trait is no type of an element. A pointer whose origin is
`MutUntrackedOrigin`, `ImmUntrackedOrigin` or `ImmStaticOrigin` may be one, and so may a pointer
or a view with an origin of places (`tupleOf`).
`Optional[T]` names a type of optional values in the same way. Either may be
the type of the elements of a list, an array or a view. `Dict[K, V]` names
one of dictionaries, `Set[K]` one of sets, and `Variant[A, B]` one of variants. `StaticTuple[T, 3]` and `IndexList[3]` name one of static
tuples, whose elements `staticElement` allows. `Counter[K]`, `Deque[T]`, `LinkedList[T]`, `BinaryHeap[T]` and
`BitSet[n]` name types of the other collections. The elements of a heap must be `ordered`. A $`K` that cannot be the type
of a key (`keyTy`) is a `typeMismatch` wherever the type is written.
Once the type before it has its name, `Atomic[T].m(…)` is a call of a method of that type.
:::

:::readable MojoGrimoire.Parse.keyGenerics MojoGrimoire.Parse.Ty.writtenKey MojoGrimoire.Parse.FnParams.writtenKeys
*Rule: a written type of keys.* The $`K` of `Dict[K, V]`, `Set[K]` and `Counter[K]` must be
the type of a key (`keyTy`). A tuple, an optional value and a shared owner are
keys when all that they hold is, and so are a list and an array. A set is a key
when its elements can also be copied, and a `StaticString` always is. Any other type of
the library, such as that of a variant, is one when its values have a hash. Any other
$`K` is a `typeMismatch` wherever the type is written.
:::

:::readable MojoGrimoire.Parse.structText
*Rule: the names of tuples, optional values and structs.* An optional value
is `Optional[T]`. A tuple is `Tuple[T, U]` with the types of its elements, but
inside the name of another type it is `Tuple[<unprintable>, {}]`, and so for a
variant. An owner
is `ArcPointer[T]` or `OwnedPointer[T]`. A character is `Codepoint`. A static tuple is `StaticTuple[T, 3]`, and a list of indices
`IndexList[3, int64]`. Inside another type, their number is written with its
type, `3 : SIMD[DType.int, 1]`. A struct of
the program has its own name, with the values of its parameters if it has any:
`Box[Int]` is `Box[SIMD[DType.int, 1]]`. Two types deep or more, that name
starts with the name of its file, as in `List[List[main.P]]` for a struct `P`
of the file `main.mojo`.
:::

:::readable MojoGrimoire.Parse.tableText MojoGrimoire.Parse.hashBuilderText
*Rule: the names of dictionaries and sets.* A dictionary is `Dict[K, V]` and a set
`Set[T, Hasher=H]`, where `H` is the name of the function that hashes the keys.
Inside the name of another type they are `Dict[K, V, H]` and `Set[T, H]`, where
`H` also says the module that declares it. Two types deep or more, so do `Dict` and
`Set` themselves. The dictionary of a `**k` is `StringDict[V]`, with its module at that depth.
:::

:::readable MojoGrimoire.Parse.heldTyText
*Rule: the type in the text of an error.* `DictKeyError[K]` and
`EmptyOptionalError[T]` name a type as inside the name of another type: that of
a missing key `(1, 2)` is `DictKeyError[Tuple[<unprintable>, {}]]()`.
:::

:::readable MojoGrimoire.Parse.programTuples MojoGrimoire.Parse.declareTuple MojoGrimoire.Parse.writtenTuples
*Definition: the types of tuples of a program.* A program declares every
type of tuples that it writes, also as a type argument of a call, and that its literals have, the types of the
elements before the type that holds them. The section on the declarations
that a body needs says how the literals' types are found.
The types of optional values are declared with them, in the same rounds, and
so are those of vectors, and `Slice`, after the type of its parts. The call `Array[T, n]()` declares the type of
its elements.
:::

```pins

MojoGrimoire.Parse.tupleDecl 447329769434500295

MojoGrimoire.Parse.ordered 5909451493399574037

MojoGrimoire.Parse.tupleEquality 14746945021260389601

MojoGrimoire.Parse.tupleOrder 4713019183683452646

MojoGrimoire.Parse.tupleWriter 5840571217721222666

MojoGrimoire.Parse.elementTy 10918267772702486850

MojoGrimoire.Parse.Ty.withTuples 13157018250625022033

MojoGrimoire.Parse.FnParams.withTuples 4713355159486892981

MojoGrimoire.Parse.FunDecl.withTuples 8352642326874072036

MojoGrimoire.Parse.namesTuples 9217875235653978446

MojoGrimoire.Parse.appliedArguments 16100233940435319173

MojoGrimoire.Parse.programTuples 6012371407408022634

MojoGrimoire.Parse.declareTuple 9409316895748201911

MojoGrimoire.Parse.writtenTuples 12946784319694470705

MojoGrimoire.Parse.tuplePart 3580742161669009174

MojoGrimoire.Parse.tupleComparison 7362675288113613462

MojoGrimoire.Parse.staticCall 16161573606102691999

MojoGrimoire.Parse.structText 5778380375522469913

MojoGrimoire.Parse.argumentText 6764655002317384077

MojoGrimoire.Parse.tableText 11849677309812516536

MojoGrimoire.Parse.hashBuilderText 16462957466411959587

MojoGrimoire.Parse.undeclaredIn 15711901627822426281

MojoGrimoire.Parse.keyGenerics 17576854195470455567

MojoGrimoire.Parse.Ty.writtenKey 17554933678540386534

MojoGrimoire.Parse.FnParams.writtenKeys 17832489345333515181

MojoGrimoire.Parse.heldTyText 2403840689007176082
```
