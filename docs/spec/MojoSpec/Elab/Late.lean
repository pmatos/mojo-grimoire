import VersoManual
import MojoGrimoire.Elab.Late
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Late`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Subscripts read late: readable blocks" =>

:::moduleDocs
:::

Subscripts that Mojo reads late: a subscript of a struct that
declares `__getitem__` and `__setitem__` calls its getter when its
operation reads the operand, once every operand is evaluated
(`MojoGrimoire.Check.lateGetter`), and so does an element of an `Int`,
`SIMD[DType.int, 1]`, which declares both. The places among the getter's arguments,
and those of the subscripts read late among them, live until then, and
until then also what the later operands use, since the arguments are
evaluated in operand order. The getter destroys what it last uses right
after it is called; one that returns a reference keeps alive only what
its reference points into, which the operation uses, as a call that
returns one does.

:::readable MojoGrimoire.Elab.isWrittenLiteral
*Definition: a written literal.* `[a, b]` as a list or an array is a literal. `Tuple[…](a, b)`, `Set[…]()` and any other value of a
type that names origins is made by a call, whatever its elements are.
:::

:::readable MojoGrimoire.Elab.markLate
*Definition: an element of an `Int` read late.* The element `q[i]` of an
`Int` that is an operand read late is marked: it is wrapped with drops that
are still empty, and keeps the wrapper, with the drops of its getter, in
the explicit form. Its getter reads the base `q` and the index `i`, as the
getter of a subscript reads its arguments.
:::

:::readable MojoGrimoire.Elab.placeSlots MojoGrimoire.Elab.argSlots MojoGrimoire.Elab.isGetter MojoGrimoire.Elab.lateValue
*Definition: subscripts read late.* A subscript of a struct that declares
`__getitem__` and `__setitem__` is a call of its getter that Mojo makes
when its operation reads the operand (`lateGetter`). The places
among the getter's arguments, those that a reference returned by a call
among them points into, those of the subscripts read late among
them and those that a literal among them reads, at any depth, live until
then, and so does what the later operands use while its
arguments are evaluated. The indices of such a place are read when it is
evaluated, before the getter is called. The getter
destroys what it last uses right after it is called; when it returns a
reference, what the reference points into lives until the operation is
done, as for any call that returns one. A place that one of its arguments transfers
lives until then too, and dies in the getter. A marked element of an `Int` is
read late too, and gives a value: its getter uses its base and what its
index uses. A literal of one $`\mathsf{Int}` that holds a subscript read
late that gives a value destroys what it last uses as that subscript does.
:::

:::readable MojoGrimoire.Elab.boundOperand MojoGrimoire.Elab.refGetter MojoGrimoire.Elab.literalOrder
*Definition: the elements of a literal in read order.* A list literal reads
its elements in their order, except the subscripts read late whose getter
returns a reference. It reads what these references point into after the
other elements. If `q[0]` returns a reference into `q`, then
`[q[0], a.n]` destroys `a` before `q`. A marked element of an `Int` is a
value, and is read in its order.
:::

:::readable MojoGrimoire.Elab.readStep MojoGrimoire.Elab.inLoadOrder
*Definition: the operands of a call in read order.* A call reads the sources
of its copies and its literals first, then its plain places, each in operand
order (`MojoGrimoire.Check.LoadOrder`). What a getter's reference points into
counts as a plain place, or as a copy if it fills a `var` parameter.
:::

:::readable MojoGrimoire.Elab.lateArgs MojoGrimoire.Elab.lateArgs_eq
*Definition: what a late getter reads when it is called.* A getter that is
called late reads its arguments then, but for those that were built in their
turn into values of their own, which read their places as they were built.
:::

```pins
MojoGrimoire.Elab.placeSlots 5196932188157879485

MojoGrimoire.Elab.isGetter 15209529588391854672

MojoGrimoire.Elab.lateValue 7209491317490626473

MojoGrimoire.Elab.boundOperand 16296159735576553787

MojoGrimoire.Elab.refGetter 786217937145561398

MojoGrimoire.Elab.literalOrder 12810918456722039311

MojoGrimoire.Elab.readStep 12500410687456232685

MojoGrimoire.Elab.inLoadOrder 1632909092584325542

MojoGrimoire.Elab.markLate 6173766107068590534

MojoGrimoire.Elab.argSlots 3828810272093352331

MojoGrimoire.Elab.lateArgs 4344673242812914178

MojoGrimoire.Elab.lateArgs_eq 14811178706238861071

MojoGrimoire.Elab.isWrittenLiteral 5997826899794119658
```
