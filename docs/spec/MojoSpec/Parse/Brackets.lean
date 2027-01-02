import VersoManual
import MojoGrimoire.Parse.Brackets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Arguments in brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.BracketArg MojoGrimoire.Parse.wholeArg MojoGrimoire.Parse.bracketArg MojoGrimoire.Parse.bracketArgs
*Definition: arguments in brackets.*
$$`\begin{array}{lcl}
\mathit{args} & ::= & [\,] \mid [\mathit{arg}~(,~\mathit{arg})^*~,^?] \\
\mathit{arg} & ::= & (x =)^?~(e \mid \mathit{type} \mid \_ \mid *) \mid *e \mid {\ldots}
\end{array}`
An argument is a value or a type. What reads as both is a value. `_` leaves
out one argument, `*` those that are left, and `...` all that no other argument
gives. Every argument after `...` has a name. `*ns` passes on all that a
parameter `*ns` stands for. An argument may follow the
name of its parameter and `=`. No name may be given twice.
:::

:::readable MojoGrimoire.Parse.spellToken MojoGrimoire.Parse.endsValue MojoGrimoire.Parse.spaced MojoGrimoire.Parse.spell MojoGrimoire.Parse.closedBrackets MojoGrimoire.Parse.keyCallName MojoGrimoire.Parse.appliedArgumentLine MojoGrimoire.Parse.bracketText MojoGrimoire.Parse.typeSuffix
*Definition: names with arguments.* A name with arguments in brackets, such
as `Box[Int]` or `f[n + 1, b=True]`, is a name of its own, whose text has one
spelling whatever spaces the file has. Two spellings of one argument are the
same name; `P[1 + 2]` and `P[3]` are two names, though they are one type. A
type may have members after its brackets, as in `Box[Int].T`.
:::

:::readable MojoGrimoire.Parse.importedGenerics MojoGrimoire.Parse.appliedGenerics MojoGrimoire.Parse.appliesHere MojoGrimoire.Parse.ownName MojoGrimoire.Parse.spelledNames MojoGrimoire.Parse.appliesIn MojoGrimoire.Parse.textState
*Rule: types that need an import.* `Set[K]` is a type of sets,
`Variant[A, B]` one of variants, `StaticTuple[T, 3]` and `IndexList[3]` one of static tuples,
`Counter[K]`, `Deque[T]`, `LinkedList[T]`, `BinaryHeap[T]` and `BitSet[n]` are collections, and
`DictEntry[K, V]` the type of the pairs of a dictionary, only in a file that
imports the name. So are `ArcPointer[T]`, `Allocation[T]` and `Layout[T]` the
types of memory, `Atomic[T]` a type of atomic values, and `DictKeyError[K]` and
`EmptyOptionalError[T]` types of errors. In any other file it is a type of that name that the
program declares, or none, although the program may have such values. The
same holds for a name inside the brackets of another, as in `Box[Set[Int]]`.
Where the text of a name is read again, what it applies tells which of these
names its file imports.
:::

:::readable MojoGrimoire.Parse.atomicScope MojoGrimoire.Parse.atomicArguments
*Definition: the brackets of an `Atomic`.*

$$`\mathsf{Atomic}~[\mathit{type}~(, \mathsf{scope} = \mathit{string})^?]`

A second argument without that name fits no parameter, which is `arityMismatch`.
:::

:::readable MojoGrimoire.Parse.spelledGenerics MojoGrimoire.Parse.spelledOut MojoGrimoire.Parse.sizedArguments MojoGrimoire.Parse.knownSize
*Rule: library types with named arguments.* The arguments of a generic type of the
library may follow the names of its parameters, and `...` leaves the others open:
`Array[length=3, T=Int]`, `Dict[V=Int, ...]`. `List` takes its argument by position
alone, and `IndexList` the type of its numbers by name alone, so `IndexList[3, 3]` has an argument too many.
:::

:::readable MojoGrimoire.Parse.typeOfWord MojoGrimoire.Parse.isTypeOf MojoGrimoire.Parse.typeOfArgs MojoGrimoire.Parse.typeOfText MojoGrimoire.Parse.atTypeOf
*Definition: `type_of(e)`.* The word `type_of` with an expression or a type in
parentheses is a type, which may have members and arguments in brackets after
it, as in `type_of(p).n`. It too is a name with one spelling.
:::

:::readable MojoGrimoire.Parse.called MojoGrimoire.Parse.byteMethods MojoGrimoire.Parse.appliedPlace
*Rule: brackets after a name in an expression.* After a name that is no
variable, or after the name of a member, brackets hold arguments when they
hold several of them, one with the name of its parameter, a type that is
no value, also the type that `alloc[T](n)` takes, or nothing before the arguments of a call, as in `f[](x)`. So does a
single value after the name of a method of vectors that is called,
`v.slice[4]()`, of a method that takes an order of bytes, `x.as_bytes[endian=e]()`, or of
a method of a variant, an array or a `BitSet`, `a.repeat[2]()`. Any other single value, or a
slice, reads as an index, and is an argument
when the name turns out to be a declaration with parameters.
:::

:::readable MojoGrimoire.Parse.atUnitIndex
*Rule: a unit in brackets.* Brackets that begin with `byte=`, `codepoint=` or `grapheme=`
hold the index of a text, and no arguments of a declaration.
:::

```pins
MojoGrimoire.Parse.BracketArg 12919917359110622083

MojoGrimoire.Parse.wholeArg 18066781991054506675

MojoGrimoire.Parse.bracketArg 17560503366759122049

MojoGrimoire.Parse.bracketArgs 11380890855474006445

MojoGrimoire.Parse.spellToken 13374410079166916822

MojoGrimoire.Parse.endsValue 14181395419073543198

MojoGrimoire.Parse.spaced 11541523582156981206

MojoGrimoire.Parse.spell 3909634552229224102

MojoGrimoire.Parse.closedBrackets 3300592510890515622

MojoGrimoire.Parse.bracketText 4286239752796132433

MojoGrimoire.Parse.typeSuffix 17896807311130682847

MojoGrimoire.Parse.appliedPlace 5575324904185937140

MojoGrimoire.Parse.called 11689167315280487961

MojoGrimoire.Parse.importedGenerics 9554084909762948626

MojoGrimoire.Parse.spelledNames 8864213504672124606

MojoGrimoire.Parse.appliesIn 15329167045907834686

MojoGrimoire.Parse.textState 11208697086007342065

MojoGrimoire.Parse.ownName 10680956091985693565

MojoGrimoire.Parse.atUnitIndex 1113511919057784990

MojoGrimoire.Parse.typeOfWord 10437693099613494332

MojoGrimoire.Parse.isTypeOf 16098360009309501676

MojoGrimoire.Parse.typeOfArgs 10474445904002923936

MojoGrimoire.Parse.typeOfText 1953445195417491040

MojoGrimoire.Parse.atTypeOf 4200528328911365128

MojoGrimoire.Parse.appliedGenerics 9236024867036075726

MojoGrimoire.Parse.appliesHere 11055070640883273546

MojoGrimoire.Parse.appliedArgumentLine 11081199459748249478

MojoGrimoire.Parse.keyCallName 1928303414632636586

MojoGrimoire.Parse.sizedArguments 1682631670841422246

MojoGrimoire.Parse.spelledGenerics 5717085764547358798

MojoGrimoire.Parse.spelledOut 2426861626165185533

MojoGrimoire.Parse.byteMethods 5164270345528854437

MojoGrimoire.Parse.atomicScope 7339622389907872859

MojoGrimoire.Parse.atomicArguments 12779555173919720332

MojoGrimoire.Parse.knownSize 10080228773331584924
```
