import VersoManual
import MojoGrimoire.Parse.Term
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Term`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a postfix chain reads: readable blocks" =>

:::moduleDocs
:::

A postfix chain has read a place or an expression so far. The next field,
index, transfer or bracket reads from the place that it stands for.

:::readable MojoGrimoire.Parse.Term MojoGrimoire.Parse.Term.toExpr
*Definition: terms.* A postfix chain is a place when it reads fields
or indices of a name or of a call that returns a reference. A
place used where an expression is expected is read as a value.
:::

:::readable MojoGrimoire.Parse.Term.asPlace
*Definition: the place a postfix form reads.* A field, an index, a method or a
transfer reads from a place. Parentheses around a place change nothing:
`(a)^` is `a^`. After a call, a literal or any other expression in
parentheses, it reads from the location that the value names. After a transfer in
parentheses, as in `(a^).n`, it reads from `a` itself, which may not change there and
stays initialized.
:::

:::readable MojoGrimoire.Parse.atVariantType MojoGrimoire.Parse.variantValues
*Rule: brackets and arguments of a variant.* In a file that imports `Variant` or `alloc`, a
type such as `List[Int]` may stand alone in brackets, as in `v[List[Int]]` and `alloc[List[Int]](2)`. The
value of a new variant may be named, `value=x`. A name that no initializer has
is an argument too many.
:::

:::readable MojoGrimoire.Parse.staticValues
*Rule: arguments of a static tuple.* The one value for all elements of a new
static tuple may be named, `fill=x`. Any other name is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.collectionNames MojoGrimoire.Parse.memberTypes MojoGrimoire.Parse.collectionValue
*Rule: arguments of a collection.* A deque or a linked list is made of its elements, or a deque
by keywords alone (`makerNames`). `elements=` takes a value that is a list, but no list literal.
A heap and a `BitSet[n]` take no positional argument. Any other argument is
`noMatchingInit`. After the name of such a type, a `.` begins the name of a member, as in `Counter[Int].fromkeys(xs, 1)`.
:::

:::readable MojoGrimoire.Parse.atListField
*Definition: a field of `List`.* After the prelude name `List`, a field is next when
`.` and a name $`a` follow, and either `List` has no attribute $`a`, or $`a`
is a member of `List` that `=` or an augmented assignment follows.
:::

:::readable MojoGrimoire.Parse.appliedCallee
*Rule: brackets after a member.* The brackets in $`p.m[\mathit{args}](e^*)` hold
arguments of the method $`m` where the arguments read as such. When no call follows,
as in $`p.m[i, j]`, they hold the indices of an element of the field $`m`.
:::

:::readable MojoGrimoire.Parse.indexWithSelf
*Definition: `Self` in an index.* An index that names `Self` keeps the name of
the struct that it is written in, so a local variable cannot hide the type.
:::

:::readable MojoGrimoire.Parse.noArguments MojoGrimoire.Parse.pointerFrom MojoGrimoire.Parse.memoryArguments MojoGrimoire.Parse.stackedType MojoGrimoire.Parse.typedQuestion MojoGrimoire.Parse.viewFrom?
*Definition: calls of a type of pointers, and of a size.* After `Pointer[T, o]`
stand the arguments that make a pointer, or `.unsafe_dangling()`, which has none.
`size_of[T]()` and `align_of[T]()` have no arguments either. `unsafe_alloc[T](n)` has the
number of places, and may have an `alignment` by keyword.
`unsafe_stack_allocation[n, T]()` has the number in brackets, and $`T` may be a member of
`DType`. `unsafe_memset_zero[count=n](p)` has its number there too.
`Span[T, o](unsafe_ptr=p, length=n)` makes a view of $`n` values from the
pointer $`p`.
:::

:::readable MojoGrimoire.Parse.appliedCall
*Definition: what follows an applied type.* After `T[…]` stand the arguments
that make a value of the type, in parentheses, or another value by the keyword
`copy` or `move`. After `Atomic[T]` a name may
stand first, `.m(…)`, which calls that operation. The arguments of `Layout[T]`
may have names, and `Layout[T].single()` is the layout of one value. So may those of an
owner of memory.
:::

:::readable MojoGrimoire.Parse.memberOfExpected
*Definition: a member of the expected type.* `.c` and `.c(e, …)` name the
member `c` of the type that is expected where they stand: a case of an `enum`
or a `union`, or a type of numbers where a `DType` is expected. A name follows
the dot.
:::

:::readable MojoGrimoire.Parse.openCollection? MojoGrimoire.Parse.appliedTerm
*Definition: making a value of a generic type of the library.* `Counter(xs)`,
`Deque(1, 2)`, `LinkedList(1, 2)`, `BinaryHeap()` and `Index(i, j)` need no
types in brackets. `Variant(x)` is outside the grammar, as nothing tells the
other types, and no initializer fits `StaticTuple(x)`. With brackets, as in
`Variant[Int, String](x)`, the call makes a value of that type. In `v[List[Int]]` the
type is the index of a variant.
:::

:::readable MojoGrimoire.Parse.takesBrackets
*Definition: methods with arguments in brackets.* A call `x.m[…](…)` is a call of a
method of the library when $`m` is a method of vectors, variants or static
tuples that takes such arguments, as in `v.isa[Int]()`.
:::

:::readable MojoGrimoire.Parse.declaredHere
*Definition: a name declared where a value stands.* `var x`, `var (a, b)` and
`ref x` are read as expressions. No such expression is valid.
:::

:::readable MojoGrimoire.Parse.ownCall? MojoGrimoire.Parse.originCall?
*Definition: calls with an origin in the type.* `Span[T](x)` makes a view of $`x`, while `Span[T]` alone in brackets is the type, and
`V[o](x)` a value of a struct with an origin parameter. In such a struct `Self(x)` has the
origins of `Self`. `V[o].m(x)` calls a static method of the struct with that origin, and `Self.m(x)` one with the
origins of `Self`, while `V[_].m(x)` is the same call as `V.m(x)`.
:::

```pins
MojoGrimoire.Parse.declaredHere 14036172773515861761

MojoGrimoire.Parse.memberOfExpected 8572549951265438737

MojoGrimoire.Parse.noArguments 13750557666787077219

MojoGrimoire.Parse.pointerFrom 15535678932829654230

MojoGrimoire.Parse.viewFrom? 2941138764722041096

MojoGrimoire.Parse.appliedCall 14219239670090167414

MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.Term.asPlace 1975819394232702577

MojoGrimoire.Parse.atListField 15062524428773369965

MojoGrimoire.Parse.appliedCallee 3395105416270465912

MojoGrimoire.Parse.indexWithSelf 17945998974165624089

MojoGrimoire.Parse.memoryArguments 8646765609993870496

MojoGrimoire.Parse.stackedType 6209162131279057537

MojoGrimoire.Parse.typedQuestion 13017182584711659197

MojoGrimoire.Parse.atVariantType 14813999751202332107

MojoGrimoire.Parse.variantValues 1941355561996219395

MojoGrimoire.Parse.staticValues 6523938117059805805

MojoGrimoire.Parse.collectionNames 16238285633441767516

MojoGrimoire.Parse.memberTypes 8959211450393929506

MojoGrimoire.Parse.collectionValue 8951300320015419991

MojoGrimoire.Parse.openCollection? 6961974900311022662

MojoGrimoire.Parse.appliedTerm 10786081048943669563

MojoGrimoire.Parse.takesBrackets 6493939739242710510

MojoGrimoire.Parse.originCall? 3951051653327629720

MojoGrimoire.Parse.ownCall? 15156619118631385450
```
