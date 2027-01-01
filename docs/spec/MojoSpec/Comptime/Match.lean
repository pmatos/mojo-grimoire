import VersoManual
import MojoGrimoire.Comptime.Match
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What the type of an argument tells: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.constantKey MojoGrimoire.Comptime.constantAt? MojoGrimoire.Comptime.parametersOf MojoGrimoire.Comptime.appliedOf
*Definition: the declaration that a type applies.* `P[3, n]` applies `P`, with `3`
and `n` for its parameters. With `comptime Q = P[3, _]`, so does `Q[n]`.
:::

:::readable MojoGrimoire.Comptime.Found MojoGrimoire.Comptime.Found.of MojoGrimoire.Comptime.Found.isLength MojoGrimoire.Comptime.heldFunction MojoGrimoire.Comptime.Found.add MojoGrimoire.Comptime.Found.addToPack MojoGrimoire.Comptime.paramName MojoGrimoire.Comptime.mentions MojoGrimoire.Comptime.writtenArguments MojoGrimoire.Comptime.tupleParts? MojoGrimoire.Comptime.valuesOf MojoGrimoire.Comptime.genericIn? MojoGrimoire.Comptime.isSequence MojoGrimoire.Comptime.iteratorType? MojoGrimoire.Comptime.libraryMember? MojoGrimoire.Comptime.ownerArguments? MojoGrimoire.Comptime.matchTy MojoGrimoire.Comptime.matchAll MojoGrimoire.Comptime.matchArg
*Rule: inference.* What the brackets of a call leave open comes from the
types of its arguments: the declared type of each parameter is laid beside the
type of its argument, and a parameter `T` or `n` in brackets that stands alone
takes what is beside it. `Array[T, n]` beside `Array[Int, 3]` gives `T` and `n`,
and so do `StaticTuple[T, n]`, `IndexList[n]` and `BitSet[n]` beside one of these types, and
`ArcPointer[T]` and `OwnedPointer[T]` beside an owner of memory.
The type of the elements of a pointer or a view is laid beside that of the
argument's, and that of a list or an array, which converts to a view, too.
`S[*ns]` beside `S[1, 2]` gives `ns` both values, `S[a, 2]` gives `a` the first one, and
`Tuple[*Ts]` beside the type of a tuple gives `Ts` the types of its elements, and `Variant[*Ts]` beside that
of a variant those that it names. Nothing is solved: `P[n + 1]` beside `P[4]` gives nothing for `n`. The first
argument that gives a parameter a value decides. The elements of `[]` have no type
and give none. The member `IteratorType` of what a loop walks is the type of the iterator
over it, and `IteratorOwnedType` of the one that owns it.

A constant with parameters stands for its value: with
`comptime Q[k: Int] = P[k, k]`, the type `Q[n]` beside `P[3, 3]` gives `n` the
value `3`.

`SIMD[DType.t, W]` beside a vector or a number gives `W` its number of lanes when
the lanes have the type `t` and `W` is declared with the type `SIMDLength`. So does `SIMD[DType.t, Self.W]`, where `W` is a
parameter of the struct whose initializer or static method is called.
`Scalar[dt]` or `SIMD[dt, W]` beside a number or a vector gives `dt` the type of its
lanes: an `Int` gives `DType.int` and a literal such as `2.5` gives `DType.float64`. A
parameter of the type `Int` learns nothing there. A number of lanes that is still
open after its argument is a type mismatch, even when a later argument would
tell it.

An iterator of the library has a member `Element`, the type of what it gives. So with
`I: Iterator`, a condition such as `conforms_to(I.Element, Writable)` holds for the iterator of a
list of numbers and not for that of a dictionary's items.
:::

:::readable MojoGrimoire.Comptime.selfParameters
*Definition: the parameters of `Self`.* `Self.n` in a struct is the value that its parameter `n` has.
:::

:::readable MojoGrimoire.Comptime.isOpened MojoGrimoire.Comptime.opensDefault MojoGrimoire.Comptime.signatureShape
*Rule: equal signatures.* `f(x: P)`, `f(x: P[_, _])` and
`f[k: Int, j: Int](x: P[k, j])` have the same signature: two of them in one file
are a `duplicate`. So are `f(x: List)` and `f(x: List[_])`, but not
`f(x: Dict)` and `f(x: Dict[_, _])`, since the first leaves one more open.
:::

:::readable MojoGrimoire.Comptime.Found.addFunctionPack
*Rule: a function tells the types of a pack.* Where `def(*a: *Ts) thin -> Int` is expected, a function of the
type `def(a: Int, b: String) thin -> Int` gives `Int` and `String` for `Ts`.
:::

```pins
MojoGrimoire.Comptime.selfParameters 6252740975843261584

MojoGrimoire.Comptime.Found.isLength 13587604420706616972

MojoGrimoire.Comptime.Found.of 6833141575597125239

MojoGrimoire.Comptime.constantKey 7806210115701633179

MojoGrimoire.Comptime.constantAt? 14766057429324253856

MojoGrimoire.Comptime.parametersOf 12681902762796815199

MojoGrimoire.Comptime.appliedOf 1496032155593569227

MojoGrimoire.Comptime.Found 4993782313983957596

MojoGrimoire.Comptime.Found.add 1301312761210807819

MojoGrimoire.Comptime.paramName 3362934714494985796

MojoGrimoire.Comptime.mentions 11130917762983592811

MojoGrimoire.Comptime.valuesOf 8810571363566678179

MojoGrimoire.Comptime.matchTy 5634611783028817151

MojoGrimoire.Comptime.matchAll 11082660199755909251

MojoGrimoire.Comptime.matchArg 8993708197325772821

MojoGrimoire.Comptime.signatureShape 6344113407325216914

MojoGrimoire.Comptime.writtenArguments 7948343682011016938

MojoGrimoire.Comptime.genericIn? 8450948271568846454

MojoGrimoire.Comptime.isSequence 9599833643855221570

MojoGrimoire.Comptime.libraryMember? 7937186895739941728

MojoGrimoire.Comptime.isOpened 4974265094577434042

MojoGrimoire.Comptime.opensDefault 13993875737403640585

MojoGrimoire.Comptime.Found.addToPack 16196662054763140563

MojoGrimoire.Comptime.tupleParts? 11010351779638794182

MojoGrimoire.Comptime.ownerArguments? 14982976131362073008

MojoGrimoire.Comptime.heldFunction 11322663707301980766
MojoGrimoire.Comptime.Found.addFunctionPack 15010794129057179253

MojoGrimoire.Comptime.iteratorType? 5460503222394637138
```
