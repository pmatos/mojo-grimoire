import VersoManual
import MojoGrimoire.Check.ElemOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of a literal's errors: readable blocks" =>

:::moduleDocs
:::

A literal's errors come in a fixed order: the own expression of every
element first, at any depth of the literals in it, then, for a literal with
no type expected, the errors of the literals among its elements, each built
in turn, and only then the literal's own misfit and the copies of its
elements. An error of an element's own expression, or of a literal in it,
is final as soon as nothing before it in this order can be wrong, so it is
not looked for again at each level of a nesting.

:::readable MojoGrimoire.Check.CheckError.plain MojoGrimoire.Check.CheckError.mark MojoGrimoire.Check.plainly MojoGrimoire.Check.ownMarks MojoGrimoire.Check.markOwn
*Definition: a marked error.* While a literal is checked, an error of the
type pass that is final carries a mark (`settled`), which tells one of an
element's own expression from one of a literal that was built. The mark is
no part of the error, and is taken off where the literal ends (`plainly`).
Only the marks of the elements' own errors stay for a literal that is the
index of a number (`ownMarks`).
:::

:::readable MojoGrimoire.Check.ownForm MojoGrimoire.Check.ownFault MojoGrimoire.Check.ownValue MojoGrimoire.Check.firstValue MojoGrimoire.Check.isElement MojoGrimoire.Check.elementOwn MojoGrimoire.Check.rejectOwnInts
*Rule: an element's own errors.* Every error of the check of an element is
one of its own expression, but for these, which belong to its match: the
implicit copy of a place, or of the value that a call returns a reference
to, any error of a literal's match, that of a subscript read late, and that
of a name of several functions. The first element of a literal with no type
expected, which gives the literal its type, is checked by reference once
when it is a call that returns a reference, and its result is then copied
(`firstValue`).
:::

:::readable MojoGrimoire.Check.laterOwn MojoGrimoire.Check.elementArg MojoGrimoire.Check.typedOrder MojoGrimoire.Check.openOrder MojoGrimoire.Check.lenOrder
*Rule: the order in a literal.* An error of a literal among the elements
comes once the own expressions of the elements after it are typed
(`laterOwn`), so `[[1, True], nope]` reports the unknown name. An error of
the match of a literal with a written type comes once the own expressions of
all its elements are typed (`typedOrder`). In a literal with no type
expected, the literals among its elements are built next, and a copy comes
after a misfit (`openOrder`): `[[], [1, True]]` is the empty literal, and
`[xs, [1]]`, with `xs` a list, a $`\mathsf{typeMismatch}`. A literal passed to
$`\mathsf{len}` keeps its copies until all its elements are matched
(`lenOrder`).
:::

:::readable MojoGrimoire.Check.indexOrder MojoGrimoire.Check.indexCheck
*Rule: a literal as an index.* The index of a list, a range or a number
reports the own errors of the literal's elements first: `l[[True, nope]]`
reports the unknown name, and `l[[True, fm(m, 1)]]`, where `fm` takes `m`,
which cannot be copied, by `var`, reports that copy. For a list or a range,
whose `__getitem__` takes no literal, the misfit comes next, before the
copies that the literal's match makes. A place used as an index has put the
errors of its own indices in this order already, and the first of them stands,
unless a getter gives the place.
:::

:::readable MojoGrimoire.Check.arrayOrder MojoGrimoire.Check.opened MojoGrimoire.Check.sizeOf_opened
*Rule: the index of an array.* An array builds its index before
matching it. A literal loses the expected `Int` type, including in its nested
literals (`opened`). This does not increase the size of the expression
(`sizeOf_opened`). Then a call in it that may
raise is rejected where nothing may raise, and the match with
`__getitem__` comes last. With `a` an array, `a[[True, 1]]` is a
$`\mathsf{typeMismatch}` of the elements, and so is `a[[True, r(1)]]`, where
`r` raises, while `a[[1, r(1)]]` is a $`\mathsf{raisingCall}`.
:::

:::readable MojoGrimoire.Check.keepsMark MojoGrimoire.Check.deferList?
*Rule: a literal as an argument or an operand.* An error of an element's own
expression is reported at once. The match of a literal passed to a call
waits as any failed match does (`deferMatch?`). With nothing after it, an
operand that is a literal initializing a $`\mathsf{Bool}` that no
initializer of it takes is matched again with the checks of copies off, so
that `bs == [[1], [x]]` is a $`\mathsf{typeMismatch}`. A copy, or an error of
its tier, in a literal on the right of an operator comes once all its
elements are typed, so `xs == [r[p], nope]` reports the unknown name. An
element of a literal is not matched again: the literal that holds it is, as
a whole.
:::

```pins

MojoGrimoire.Check.CheckError.plain 16846761316603400753

MojoGrimoire.Check.CheckError.mark 7361598826956543580

MojoGrimoire.Check.plainly 4683357939938417214

MojoGrimoire.Check.ownMarks 6376338295519104963

MojoGrimoire.Check.markOwn 9256232073730466716

MojoGrimoire.Check.ownForm 4999905572386375452

MojoGrimoire.Check.ownFault 7641798732145642324

MojoGrimoire.Check.ownValue 9798467312212277796

MojoGrimoire.Check.firstValue 1372995477940399316

MojoGrimoire.Check.isElement 16420531498108199857

MojoGrimoire.Check.elementOwn 15949689961054693145

MojoGrimoire.Check.rejectOwnInts 10091306478722620073

MojoGrimoire.Check.laterOwn 3988682016934011255

MojoGrimoire.Check.elementArg 14167822255153122701

MojoGrimoire.Check.typedOrder 14032942379332678316

MojoGrimoire.Check.openOrder 9952416271824999764

MojoGrimoire.Check.lenOrder 6436665568298971234

MojoGrimoire.Check.indexOrder 8174864294259111702

MojoGrimoire.Check.indexCheck 293465519728109549

MojoGrimoire.Check.arrayOrder 8494152251215757238

MojoGrimoire.Check.opened 1827963051184649239

MojoGrimoire.Check.sizeOf_opened 5970151520686449217

MojoGrimoire.Check.keepsMark 8973737308435276413

MojoGrimoire.Check.deferList? 16537075636864231650
```
