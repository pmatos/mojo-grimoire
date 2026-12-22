import VersoManual
import MojoGrimoire.Check.LoadOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of operand loads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.calleeOf? MojoGrimoire.Check.getterCall MojoGrimoire.Check.getterOperand MojoGrimoire.Check.literalOperand
An operand with a deferred getter, or a marked element of an `Int`, is loaded after every operand is evaluated, and so is a literal that contains one. A literal is built then too, and reads its elements' places then. A literal of one `Int` is its element, and is loaded as that element is.
:::

:::readable MojoGrimoire.Check.refElement
A getter that returns a reference through a `mut` or `ref` `self` gives
the element itself to an operation that takes its result `mut`: the
operation changes it through the reference, and no setter stores it back.
:::

:::readable MojoGrimoire.Check.copiedField
A fieldwise construction copies a place into a field as a `var` argument is copied, among the getters, when the field holds a struct or a String. A register-passable struct that needs no destruction is read with the plain operands instead, as an `Int` is. So in `P(r, m[r])`, where the getter of `m` changes `r`, the first field holds the old `r`, unless its struct is of that kind.
:::

:::readable MojoGrimoire.Check.LoadOrder MojoGrimoire.Check.LoadOrder.param MojoGrimoire.Check.LoadOrder.rank MojoGrimoire.Check.LoadOrder.turns MojoGrimoire.Check.LoadOrder.steps MojoGrimoire.Check.LoadOrder.stepAt MojoGrimoire.Check.LoadOrder.step MojoGrimoire.Check.callLoadOrder MojoGrimoire.Check.binaryLoadOrder
A call first loads the deferred getters, builds the literals and copies the values passed to `var` parameters, in argument
order. A fieldwise construction copies the operands of some of its struct fields so (`copiedField`). The other operands follow. Operands that have turns are loaded by them in each of these steps
(`LoadOrder.turns`): a reflected operator loads its right operand first, and
a call whose arguments are given by keyword loads them in the order of its
parameters. So `show([g.n], w[g.n])` builds its
literal before it calls the getter of `w`. A one-element literal of `Int`
is loaded as its element is, and retains its getter as any literal does.
When a call borrows it through a named temporary, that cell is filled at
load. A call or `print` keeps a wrapped literal pending and releases
its places after loading its getters. A binary operation or a literal
loads a wrapped operand in the same order, releasing the wrapper's
places after its getters. When only the right operand is a late getter, it
is called before a literal on the left is built, one of one `Int`
included: in `[x.n, 8] == x[0]` the literal reads the `x.n` that the
getter leaves. The element order records the direct moves
of the enclosing operation and the literal. Their places have already
been checked against changes made while evaluating the operands. In
`print([b[0]], w[g.n], b^)` the getter still releases what it last uses.
The load of `b[0]` precedes the move of `b`, so it never reads the
empty location left by that move.
:::

:::readable MojoGrimoire.Check.getterParam MojoGrimoire.Check.takenInTurn MojoGrimoire.Check.argCore MojoGrimoire.Check.ArgTurn MojoGrimoire.Check.argTurn MojoGrimoire.Check.ArgTurn.called MojoGrimoire.Check.refGetter MojoGrimoire.Check.storedGetter MojoGrimoire.Check.builtShape MojoGrimoire.Check.builtTurn MojoGrimoire.Check.builtTurn_eq MojoGrimoire.Check.setterParams? MojoGrimoire.Check.argTurns MojoGrimoire.Check.calledArgs MojoGrimoire.Check.withTurn
An argument passed `ref` as the index of a late getter, or as the index
of the setter that `s[I] = V` calls when its getter takes that index
`ref`, whatever the setter takes, is evaluated in its turn, with the late getters in it, which make their changes then, before
the operands after it are located. What it is, without the drops and the
named temporaries that wrap it, says how: a place is located then and
stays a reference; a literal or a late getter that returns a value is
built then into a value of its own, its getters called then; a late
getter that returns a reference is called then, and the reference stays
one, as a place does, so that what it points into lives until the
getter that takes it reads it: in `two(g[h[0]], g[h[1]])`, where the
getter of `h` returns a reference into `h`, `h` lives until both getters
of `g` are called; any other expression is evaluated
then, as any argument is. Every rule about such an argument, of its
references, its changes, its loads and its evaluation, reads this one
classification. A late getter that returns a reference is
`refGetter`, one whose setter stores its result back `storedGetter`, and a
getter's setter, with the parameters of both, is `setterParams?`. Whether
an argument is built in its turn is read from its shape first: only a
literal or a late getter that returns no reference can be (`builtShape`,
`builtTurn`).
:::

:::readable MojoGrimoire.Check.loadsBack
A late getter passed `mut` whose setter stores its result back, and an
element of an `Int` passed `mut`, are stored back once their call is done:
their getters read their operands then, and destroy what they last use
only then.
:::

:::readable MojoGrimoire.Check.pendingArgs
The literal that a subscript assignment assigns is built as it is evaluated. Once every argument is evaluated, the call of the setter reads only the others.
:::

```pins
MojoGrimoire.Check.getterOperand 15645563096920029128

MojoGrimoire.Check.literalOperand 17777943947486937857

MojoGrimoire.Check.LoadOrder 10518303427843308888

MojoGrimoire.Check.LoadOrder.param 14114471326857441737

MojoGrimoire.Check.LoadOrder.rank 8163065857787679031

MojoGrimoire.Check.callLoadOrder 16037163109124737568

MojoGrimoire.Check.binaryLoadOrder 16589715385694453771

MojoGrimoire.Check.pendingArgs 14719086994462742153

MojoGrimoire.Check.LoadOrder.steps 3565277946933176274

MojoGrimoire.Check.LoadOrder.step 1516064556074222461

MojoGrimoire.Check.copiedField 14415203469755067983

MojoGrimoire.Check.refElement 8032019108262869139

MojoGrimoire.Check.getterCall 2814939343657690333

MojoGrimoire.Check.LoadOrder.stepAt 9928434212951651591

MojoGrimoire.Check.loadsBack 8785662107685425074

MojoGrimoire.Check.calleeOf? 2233011578011187251

MojoGrimoire.Check.takenInTurn 11632578149178081640

MojoGrimoire.Check.withTurn 6764719904137706642

MojoGrimoire.Check.getterParam 6362629146765019878

MojoGrimoire.Check.argCore 15066222334157177887

MojoGrimoire.Check.ArgTurn 7922268626294258490

MojoGrimoire.Check.argTurn 7948711811072958609

MojoGrimoire.Check.ArgTurn.called 13494312925670421744

MojoGrimoire.Check.argTurns 12902341667113325898

MojoGrimoire.Check.calledArgs 17653127787159835689

MojoGrimoire.Check.setterParams? 9713159959218230333

MojoGrimoire.Check.refGetter 9269592245647442178

MojoGrimoire.Check.storedGetter 13487352041389888293

MojoGrimoire.Check.builtShape 15869632602531180581

MojoGrimoire.Check.builtTurn 92686289606211501

MojoGrimoire.Check.builtTurn_eq 16143639477156305640

MojoGrimoire.Check.LoadOrder.turns 10555990090392293756
```
