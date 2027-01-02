import VersoManual
import MojoGrimoire.Comptime.Opened
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Open types: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.splitText MojoGrimoire.Comptime.writtenType? MojoGrimoire.Comptime.constantNamed? MojoGrimoire.Comptime.renamedWords MojoGrimoire.Comptime.renamedTy
*Definition: reading a type by its text.* `P[3, _]` is the name `P` with one
list of arguments in brackets, and `Q[1][2]` the name `Q` with two. A name may be
that of a constant, which stands for the type that is its value.
:::

:::readable MojoGrimoire.Comptime.openLibrary MojoGrimoire.Comptime.countedLibrary MojoGrimoire.Comptime.libraryParams? MojoGrimoire.Comptime.opensLibrary MojoGrimoire.Comptime.libraryTy MojoGrimoire.Comptime.openApplied?
*Definition: generic types of the library.* `List`, `Optional`, `Set`, `Dict`,
`Array`, `SIMD`, `Scalar`, `StaticTuple`, `IndexList`, `BitSet`, `Counter`,
`Deque`, `LinkedList`, `BinaryHeap`, `DictKeyError`, `EmptyOptionalError` and `Atomic` have parameters as a struct of the program
does, and may leave them open or give them by name: `Array[_, 2]`, `SIMD[_, 4]`,
`StaticTuple[size=2, T=_]`. The parameter of `Deque` and `LinkedList` is called
`ElementType`, that of `Counter` is `V`, and that of `DefaultHashBuilder` is `H`. `ArcPointer`, `OwnedPointer`, `MaybeUninit` and `Atomic` have the
parameter `T`, in a file that
imports them. The elements of an open `List` or `Array` may have any type, `AnyType`, and so may what an open
`Optional`, `ArcPointer` or `OwnedPointer` holds. Those of an open `Deque` or `LinkedList` and the values of a `Dict` are
`Movable`, and the keys of a `Dict` and the elements of a `Set` are `Equatable` and `Hashable` as well: a program does not
know that they can be copied or destroyed. A struct or a constant of the program that has such a name hides the type.
:::

:::readable MojoGrimoire.Comptime.defaultedLibrary MojoGrimoire.Comptime.namesIndexType
*Definition: a parameter with a default value.* `Dict`, `Set`, `Counter` and
`IndexList` have one more parameter, which has a default value: `Dict[_, _]`
leaves two open, and a bare `Dict` or `Dict[...]` three. That of `IndexList` is the
type of its numbers, which a program gives by its name:
`IndexList[2, element_type=DType.int32]` leaves nothing open.
:::

:::readable MojoGrimoire.Comptime.opensIn MojoGrimoire.Comptime.openTy
*Rule: open types.* `P[3, _]` leaves the second parameter of `P` open, `P[...]`
and a bare `P` leave all of them open. `D[3]` leaves none open when the other
parameters have default values, which a bare `D` does not use. `SIMD[t]` leaves none
open either, and is no type. Inside another
type only brackets leave a parameter open: in `List[P[3, _]]` one is open, and
`List[P]` is no type.
:::

:::readable MojoGrimoire.Comptime.openedSig MojoGrimoire.Comptime.openedParams MojoGrimoire.Comptime.isParamOf MojoGrimoire.Comptime.openedDecls MojoGrimoire.Comptime.takesOpen MojoGrimoire.Comptime.withOpened
*Rule: open types in a signature.* An argument of a function, of a method or of an
initializer may have an open
type. Each parameter that the type leaves open is then a parameter of the
function, which only the argument gives: `def f(x: P[3, _])` means
`def f[b: Int, //](x: P[3, b])`, but for the name `b`, which the program reads as
`x.b`. No call gives such a parameter in brackets, and two arguments have
parameters of their own. So does an argument declared `Some[K]`, whose one type
parameter `K` bounds. An open parameter that takes any number of values, as that of
`struct S[*ns: Int]`, stays one: `def f(x: S)` means `def f[*ns: Int](x: S[*ns])`, and
`def f(x: Tuple)` means `def f[*Ts: Movable](x: Tuple[*Ts])`, as a bare `Variant` does. The type of a parameter in brackets may be open in the same
way, `def f[v: P[3, _]]()`, and the value of that parameter tells what is open. A parameter in brackets hides
a struct of its name, so in `def f[P: AnyType](x: P)` nothing is open.
:::

:::readable MojoGrimoire.Comptime.paramName MojoGrimoire.Comptime.ownParam?
*Definition: the parameter that an argument names.* In the brackets of a type, `n` names the parameter `n`, and so does `Self.n` in a struct that has it.
:::

:::readable MojoGrimoire.Comptime.selfParameters
*Definition: the parameters of `Self`.* `Self.n` in a struct is the value that its parameter `n` has.
:::

:::readable MojoGrimoire.Comptime.openedClaims
*Rule: what an open type asks.* A struct with a claim, `struct B[n: Int]() where n > 0`, may leave its parameter open in the
type of an argument, `x: B[_]`. A value that is passed has met the claim, so the function may rely on it.
:::

```pins
MojoGrimoire.Comptime.selfParameters 6252740975843261584

MojoGrimoire.Comptime.paramName 3362934714494985796

MojoGrimoire.Comptime.ownParam? 1614341672658354389

MojoGrimoire.Comptime.isParamOf 8944690251835793513

MojoGrimoire.Comptime.splitText 16657628226416641751

MojoGrimoire.Comptime.writtenType? 13966419977740893723

MojoGrimoire.Comptime.constantNamed? 1127281589417245817

MojoGrimoire.Comptime.renamedWords 10569843069074362291

MojoGrimoire.Comptime.renamedTy 6493705099756607928

MojoGrimoire.Comptime.openLibrary 2444181953852505033

MojoGrimoire.Comptime.libraryParams? 1704406855076468019

MojoGrimoire.Comptime.libraryTy 365308964433133177

MojoGrimoire.Comptime.openApplied? 9919341906907569201

MojoGrimoire.Comptime.opensIn 13720374554061601926

MojoGrimoire.Comptime.openTy 1249163689553076385

MojoGrimoire.Comptime.openedSig 4971939548240568913

MojoGrimoire.Comptime.openedParams 3189898265552959906

MojoGrimoire.Comptime.openedDecls 9956368010921736144

MojoGrimoire.Comptime.takesOpen 13402336271450610548

MojoGrimoire.Comptime.withOpened 17310548882334936744

MojoGrimoire.Comptime.countedLibrary 10746673377682630665

MojoGrimoire.Comptime.opensLibrary 4147736950007317273

MojoGrimoire.Comptime.defaultedLibrary 10127242466798157981

MojoGrimoire.Comptime.namesIndexType 7856463836393091816

MojoGrimoire.Comptime.openedClaims 6979873566711137480
```
