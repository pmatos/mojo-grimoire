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

:::readable MojoGrimoire.Parse.variantValues MojoGrimoire.Parse.bareVariant
*Rule: arguments of a variant.* The
value of a new variant may be named, `value=x`, or given by a function, `init_with=f`. A name that no initializer has
is an argument too many. `Variant(copy=v)` and `Variant(move=v^)` have the type of $`v`. One other value alone, as in
`Variant(3)`, does not tell the types, a `violatedConstraint`, and more values or none are a `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.staticValues
*Rule: arguments of a static tuple.* The one value for all elements of a new
static tuple may be named, `fill=x`. Any other name is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.collectionNames MojoGrimoire.Parse.memberTypes MojoGrimoire.Parse.extendedMember MojoGrimoire.Parse.collectionValue
*Rule: arguments of a collection.* A deque or a linked list is made of its elements, or a deque
and a dictionary by keywords alone (`makerNames`). `elements=` takes a value that is a list, but no list literal.
A dictionary, a heap, a `BitSet[n]` and a `DefaultHashBuilder[H]` take no positional argument. Any other argument is
`noMatchingInit`. After the name of such a type, of `Optional`, of `Set` or of a type that an extension adds members to, a `.` begins the name of a member, as in `Counter[Int].fromkeys(xs, 1)`.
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

:::readable MojoGrimoire.Parse.noArguments MojoGrimoire.Parse.pointerFrom MojoGrimoire.Parse.memoryArguments MojoGrimoire.Parse.stackedType MojoGrimoire.Parse.typedQuestion
*Definition: calls of a type of pointers, and of a size.* After `Pointer[T, o]`
stand the arguments that make a pointer, or `.unsafe_dangling()`, which has none. A member that an extension gives `Pointer` may stand there too.
`size_of[T]()` and `align_of[T]()` have no arguments either, and $`T` may be a member of
`DType`. Neither takes a type that leaves out an origin (`MojoGrimoire.Check.layoutError?`). `unsafe_alloc[T](n)` has the
number of places, and may have an `alignment` by keyword.
`unsafe_stack_allocation[n, T]()` has the number in brackets, and $`T` may be a member of
`DType` too. `unsafe_memset_zero[count=n](p)` has its number there too.
:::

:::readable MojoGrimoire.Parse.appliedCall
*Definition: what follows an applied type.* After `T[…]` stand the arguments
that make a value of the type, in parentheses, or another value by the keyword
`copy` or `move`. After `Atomic[T]` a name may
stand first, `.m(…)` or `.m[…](…)` with an ordering, which calls that operation. The only name
that its argument may have is `value`. The arguments of `Layout[T]`
may have names, and `Layout[T].single()` is the layout of one value. So may those of an
owner of memory.
:::

:::readable MojoGrimoire.Parse.memberOfExpected
*Definition: a member of the expected type.* `.c` and `.c(e, …)` name the
member `c` of the type that is expected where they stand: a case of an `enum`
or a `union`, or a type of numbers where a `DType` is expected. A name follows
the dot.
:::

:::readable MojoGrimoire.Parse.openCollection? MojoGrimoire.Parse.misfitCall MojoGrimoire.Parse.appliedTerm MojoGrimoire.Parse.typeAlone? MojoGrimoire.Parse.indexList
*Definition: making a value of a generic type of the library.* `Counter(xs)`,
`Deque(1, 2)`, `LinkedList(1, 2)`, `BinaryHeap()` and `Index(i, j)` need no
types in brackets. No initializer fits `StaticTuple(x)`, nor `Dict[K](x)`, which lacks a type (`lacksArguments`). None of `Set` and `Counter`
has a name for an argument, but for `copy` and `move`, so `Set[Int](capacity=4)` is `noMatchingInit` too. An `Optional` has one, `value`, and a `Tuple` none. With brackets, as in
`Variant[Int, String](x)`, the call makes a value of that type. A type with
no call after it stands for itself: in `v[List[Int]]` it is the
index of a variant, and in `print(List[Int])` a value.
:::

:::readable MojoGrimoire.Parse.namesVariant MojoGrimoire.Parse.takesBrackets
*Definition: methods with arguments in brackets.* A call `x.m[…](…)` is a call of a
method of the library when $`m` is a method of vectors, variants or static
tuples that takes such arguments, as in `v.isa[Int]()`, or the initializer of a type of variants, `V.__init__[Int](3)`.
:::

:::readable MojoGrimoire.Parse.declaredHere
*Definition: a name declared where a value stands.* `var x`, `var (a, b)` and
`ref x` are read as expressions. No such expression is valid.
:::

:::readable MojoGrimoire.Parse.ownCall? MojoGrimoire.Parse.originCall?
*Definition: calls with an origin in the type.* `Span[T](x)` makes a view of $`x`, while `Span[T]` alone in brackets, or before a member that an extension gives `Span`, is the type, and
`V[o](x)` a value of a struct with an origin parameter. In such a struct `Self(x)` has the
origins of `Self`. `V[o].m(x)` calls a static method of the struct with that origin, and `Self.m(x)` one with the
origins of `Self`, while `V[_].m(x)` is the same call as `V.m(x)`.
:::

```pins
MojoGrimoire.Parse.declaredHere 14036172773515861761

MojoGrimoire.Parse.memberOfExpected 8572549951265438737

MojoGrimoire.Parse.noArguments 13750557666787077219

MojoGrimoire.Parse.pointerFrom 1546454632060514597

MojoGrimoire.Parse.appliedCall 6631518338472565110

MojoGrimoire.Parse.Term 12320195242334126305

MojoGrimoire.Parse.Term.toExpr 14255258425248099652

MojoGrimoire.Parse.Term.asPlace 1975819394232702577

MojoGrimoire.Parse.appliedCallee 3395105416270465912

MojoGrimoire.Parse.indexWithSelf 17945998974165624089

MojoGrimoire.Parse.memoryArguments 8646765609993870496

MojoGrimoire.Parse.stackedType 8441825354871671451

MojoGrimoire.Parse.typedQuestion 6128684174551596950

MojoGrimoire.Parse.variantValues 10781400251868121173

MojoGrimoire.Parse.staticValues 6523938117059805805

MojoGrimoire.Parse.collectionNames 11578091738157831253

MojoGrimoire.Parse.memberTypes 5725137024243077448

MojoGrimoire.Parse.collectionValue 13286511710954979711

MojoGrimoire.Parse.openCollection? 9451016870854459132

MojoGrimoire.Parse.appliedTerm 15021233855956433020

MojoGrimoire.Parse.misfitCall 17293650282564878296

MojoGrimoire.Parse.takesBrackets 2007178866187194015

MojoGrimoire.Parse.originCall? 16641570668566505913

MojoGrimoire.Parse.typeAlone? 9652607452095454945

MojoGrimoire.Parse.ownCall? 15156619118631385450

MojoGrimoire.Parse.bareVariant 9556812705961628548

MojoGrimoire.Parse.namesVariant 16854536523498417511

MojoGrimoire.Parse.indexList 10254356149330790882

MojoGrimoire.Parse.extendedMember 4890688139375517332
```
