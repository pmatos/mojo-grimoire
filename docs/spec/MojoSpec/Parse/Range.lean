import VersoManual
import MojoGrimoire.Parse.Range
import MojoGrimoire.Parse.HiddenTypes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Inference of range values" =>

:::moduleDocs
:::

The library function `range` gives a value whose type follows its
arguments. A local declaration of the same name takes precedence.

:::readable MojoGrimoire.Parse.dequeEntries
*Rule: a subscript of a deque.* `d[i]` is a reference to an element, as for a list. A
negative constant is an error, and another index that is out of range stops the program.
:::

:::readable MojoGrimoire.Parse.InferredPlace MojoGrimoire.Parse.valuePlace MojoGrimoire.Parse.TyEnv.rangeRead MojoGrimoire.Parse.InferredPlace.read MojoGrimoire.Parse.InferredPlace.shown (pin := MojoGrimoire.Parse.TyEnv.indexInfo) (pin := MojoGrimoire.Check.subscriptType) (pin := MojoGrimoire.Check.bindsSourceName) (pin := MojoGrimoire.Check.typeNameError) (pin := MojoGrimoire.Parse.TyEnv.collectionType)
*Subscripts.* For a range `r`, the expression `r[i]` reads
`r.__getitem__(i)`, even where a reference is expected. The type
of the receiver determines this choice. An integer result alone
could also be a list element or an integer lane. The range index
is inferred without an expected type. So is an index into a String or a
tuple. An index into a tuple that is known before the program runs names a
field (`tupleElement`), and one into a variant names a type (`variantPlace?`).
A member of a type, such as a case or `Int.MAX`, is a
value too, also where it stands at the start of a longer place.
In particular, `s[[0]]` fails to match the positional getter even in
an assignment or reference binding. When a range hides the name
`List` or `Array`, a subscript that has the form of a collection
type, such as `List[Int]`, can fail to resolve. It then supplies no
integer result to serve as a loop source.
A subscript may also stand after a value that is no variable, as in
$`[1, 2][0]`, whose literal takes the type it has on its own (`valuePlace`).
An index into a pointer names the place that many values after its target.
:::

:::readable MojoGrimoire.Parse.foundOnce MojoGrimoire.Parse.lengthPlace
*Definition: the length of an array.* `a.length` is the number of elements of
an array $`a`, an `Int` that its type gives. It does not read $`a`, which may have
no value yet or no longer, and which dies as if the text did not name it. A call
or a subscript on the way to the array still runs, as in `f().length`. It is no
place: an assignment to it is `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.sizeOf_name_pos MojoGrimoire.Parse.sizeOf_expr_pos
*Lemma: a place is larger than what it is taken from.* A name and an index
each have a size. So the inference of a place comes to an end when it goes on
with the place before the last field or index.
:::

:::readable MojoGrimoire.Parse.typeMemberMark MojoGrimoire.Parse.TyEnv.memberPlace
*Definition: a member of a type at the start of a place.* In `E.a.f()` the
receiver is the value `E.a`. It has no name, so the place starts from that
value.
:::

:::readable MojoGrimoire.Parse.TyEnv.rangeAnnotation MojoGrimoire.Parse.TyEnv.rangeArgOutside
*An overloaded name in a type.* A range value used to initialize a
variable or parameter whose annotation names the overloaded function
`range` remains outside the subset.
:::

:::readable MojoGrimoire.Parse.TyEnv.rangeCallOutside MojoGrimoire.Parse.rangeMemberOutside (pin := MojoGrimoire.Check.boundRangeMethod) (pin := MojoGrimoire.Check.rangeMethodBuilder)
*Other uses.* A request for a range's length, `len(r)` or
`r.__len__()`, is valid in form. Reversal and the private counts
of a strided range are outside the subset.
Other uses outside the subset include `bounds()`, which returns a tuple,
and a method used by name without a call. A malformed range call
directly inside `reversed` also remains outside the subset. The same
call in an earlier binding, or inside `len`, `iter` or `next`, keeps its
error. A name the range lacks gives `unknownAttribute`.
:::

```pins
MojoGrimoire.Parse.foundOnce 3170126890652523442

MojoGrimoire.Parse.lengthPlace 8503673408324556043
MojoGrimoire.Check.boundRangeMethod 10186734423764809593

MojoGrimoire.Check.rangeMethodBuilder 11554001467787138864

MojoGrimoire.Parse.TyEnv.rangeRead 8585789639988952961


MojoGrimoire.Parse.TyEnv.rangeAnnotation 409479243432182676

MojoGrimoire.Parse.TyEnv.rangeArgOutside 14012144873535678504

MojoGrimoire.Parse.TyEnv.rangeCallOutside 14245293175921485503

MojoGrimoire.Parse.rangeMemberOutside 756639389577240884

MojoGrimoire.Parse.valuePlace 16763808968687831857

MojoGrimoire.Parse.InferredPlace 6583239085789386852

MojoGrimoire.Parse.InferredPlace.read 18181563173730226444

MojoGrimoire.Parse.TyEnv.indexInfo 6727735026137697166

MojoGrimoire.Check.subscriptType 2738321715179322728

MojoGrimoire.Check.bindsSourceName 11252559561738792655

MojoGrimoire.Check.typeNameError 12858279880125092598

MojoGrimoire.Parse.TyEnv.collectionType 16432851208522736244

MojoGrimoire.Parse.sizeOf_name_pos 7187730299064532334

MojoGrimoire.Parse.sizeOf_expr_pos 18232738722171236386

MojoGrimoire.Parse.typeMemberMark 15771493292600711086

MojoGrimoire.Parse.TyEnv.memberPlace 13658220388536139834

MojoGrimoire.Parse.dequeEntries 9994622563342470797

MojoGrimoire.Parse.InferredPlace.shown 16964504970327172743

```
