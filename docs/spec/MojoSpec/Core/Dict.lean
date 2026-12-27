import VersoManual
import MojoGrimoire.Core.Dict
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The types of dictionaries" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.isDictTy MojoGrimoire.Core.isSetTy MojoGrimoire.Core.isKeywordDictTy MojoGrimoire.Core.entriesField MojoGrimoire.Core.visitedName MojoGrimoire.Core.visitedPair MojoGrimoire.Core.tableField MojoGrimoire.Core.isHashBuilder
*Definition: a type of dictionaries.* `Dict[K, V]`, `StringDict[V]` and `Set[T]` are types like that of a
struct, named by their text as a type of tuples is. Where the keys or the values are views or pointers, the type names
their origins too. A dictionary holds two
lists that no program can name: its pairs, in the order of the slots of its
hash table, and the table. A reference that a method of the dictionary
returns points into one of the pairs. A set holds its elements in the same way. A loop reaches the pairs
through a hidden reference. The pair whose key or value it visits has a hidden name too, so that a pointer to the loop's
variable has an origin. Each of the types may name what makes the hashers of its keys, `DefaultHashBuilder[H]`,
as its last argument.
:::

:::readable MojoGrimoire.Core.dictCall MojoGrimoire.Core.setCall MojoGrimoire.Core.bracesCall MojoGrimoire.Core.setTypeCall MojoGrimoire.Core.literalMethod
*Definition: literals in braces.* Before its type is known, a literal
$`\{k_1 : v_1, \ldots, k_n : v_n\}` is a call whose arguments are all the keys and
then all the values. So the keys are evaluated first, left to right, and
then the values. Braces with no pair in them, `{}` among them, are another
such call, of the elements, and so is `Set(…)`.
:::

:::readable MojoGrimoire.Core.inCall MojoGrimoire.Core.notInCall
*Definition: `in` and `not in`.* Before the types of the operands are known,
`a in b` is a call of a function with that name, and `a not in b` of
another, which stands for `not (a in b)`.
:::

:::readable MojoGrimoire.Core.isCounterTy MojoGrimoire.Core.counterCall MojoGrimoire.Core.isDequeTy MojoGrimoire.Core.isSequenceTy MojoGrimoire.Core.isBitSetTy MojoGrimoire.Core.dequeCall MojoGrimoire.Core.linkedListCall MojoGrimoire.Core.heldDequeCall MojoGrimoire.Core.bitSetCall
*Definition: the types of the other collections.* `Counter[K]`, `Deque[T]`, `LinkedList[T]`, `BinaryHeap[T]` and
`BitSet[n]` are types of the same kind. A counter holds what a dictionary to
`Int` does, and each of the others a list of its elements. `Counter(…)`, `Deque(…)`,
`LinkedList(…)` and `BitSet(…)` without a type are calls until the arguments have given it.
:::

:::readable MojoGrimoire.Core.sizeKeywords MojoGrimoire.Core.makerNames MojoGrimoire.Core.keywordMaker?
*Definition: arguments that only a keyword gives.* A deque takes `capacity`, `min_capacity`,
`maxlen` and `shrink`, and before them the list `elements`. A heap takes
`capacity`, as a dictionary does, and `BitSet[n]` another such set, `resized_from`. Those that are left out
have the values 64, 64, no limit, `True` and 0.
:::

:::readable MojoGrimoire.Core.copyingLookups MojoGrimoire.Core.copyingSets MojoGrimoire.Core.copyingDeques MojoGrimoire.Core.countingOperators MojoGrimoire.Core.searchMethods MojoGrimoire.Core.constrainedLookup MojoGrimoire.Core.constrainedMethod MojoGrimoire.Core.destroyingDictMethods MojoGrimoire.Core.destroyingSetMethods
*Rule: methods that need copies.* `find`, `update`, `|`, `|=`, `==` and `!=`
copy or compare the pairs of a dictionary. One whose keys or values cannot
be copied does not have them, and calling one is a `violatedConstraint`, as is
a comparison of tuples, or `==` and `!=` of variants or of shared owners, whose
values lack it. The same holds for every method of a set that takes another set,
even when it copies nothing, for `peek`, `peekleft`, `+` and `*` of a deque, and for `into_managed` of memory
for values whose destruction does something.
A method that may destroy a pair, such as `pop`, `update` or `|=`, needs keys and values that are `Deinitable`,
and so does `d[k] = v`. Without that the call is a `violatedConstraint`, and an `unprovenConstraint` when a type parameter lacks
the bound. `pop` with a key alone destroys only the key. A set needs `Deinitable` elements for `add`, `clear`, `remove`,
`discard` and every method that takes another set, but not to compare the two.
The operators of a counter that make another one need one that can be destroyed.
A deque or a linked list has `==`, `!=`, `in`, `count` and `index` only when its elements can be compared.
:::

:::readable MojoGrimoire.Core.openBracesCall MojoGrimoire.Core.openBracesIn MojoGrimoire.Core.bracedCall MojoGrimoire.Core.unbraced
Braces as an argument have no type before the declaration that the call runs is chosen, and the value
that they stand for is made when the call takes its arguments.
:::

```pins
MojoGrimoire.Core.isSetTy 6892298015554210491

MojoGrimoire.Core.isDictTy 4435691756827782007

MojoGrimoire.Core.entriesField 13470830320684516676

MojoGrimoire.Core.tableField 10718768368379415194

MojoGrimoire.Core.dictCall 16917814273420483728

MojoGrimoire.Core.literalMethod 8295479410554209327

MojoGrimoire.Core.copyingLookups 12769608295199296786

MojoGrimoire.Core.constrainedLookup 7677584677328504698

MojoGrimoire.Core.constrainedMethod 10952721800729614098

MojoGrimoire.Core.setCall 6002696378027110187

MojoGrimoire.Core.bracesCall 7538800058063889152

MojoGrimoire.Core.setTypeCall 4419436237858813317

MojoGrimoire.Core.inCall 13370227648203675311

MojoGrimoire.Core.notInCall 12362436597748203830

MojoGrimoire.Core.copyingSets 7250365542094946706

MojoGrimoire.Core.isCounterTy 3852670328561720581

MojoGrimoire.Core.counterCall 1097850571597027378

MojoGrimoire.Core.isDequeTy 9490519687883689695

MojoGrimoire.Core.isSequenceTy 1523954987971935208

MojoGrimoire.Core.isBitSetTy 10243151636417788269

MojoGrimoire.Core.dequeCall 5205626357834926310

MojoGrimoire.Core.linkedListCall 10184252962306837332

MojoGrimoire.Core.heldDequeCall 7437847561174009453

MojoGrimoire.Core.sizeKeywords 12655736781590467118

MojoGrimoire.Core.makerNames 2582523570554484240

MojoGrimoire.Core.keywordMaker? 17032256038326423036

MojoGrimoire.Core.copyingDeques 11168248475860437673

MojoGrimoire.Core.isKeywordDictTy 12286752257173035893

MojoGrimoire.Core.bitSetCall 5551296597706690967

MojoGrimoire.Core.visitedName 11487957272078487844

MojoGrimoire.Core.searchMethods 16902607126192905273

MojoGrimoire.Core.visitedPair 17369478398841312105
MojoGrimoire.Core.openBracesCall 4040245109876455093

MojoGrimoire.Core.openBracesIn 6226478272932221023

MojoGrimoire.Core.bracedCall 15766454924477975819

MojoGrimoire.Core.unbraced 4735170666123912051

MojoGrimoire.Core.isHashBuilder 9361832703802231626

MojoGrimoire.Core.destroyingDictMethods 5608623613117842019

MojoGrimoire.Core.countingOperators 14320397991800460474

MojoGrimoire.Core.destroyingSetMethods 14696699617320012227
```
