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

:::readable MojoGrimoire.Check.selfElement MojoGrimoire.Check.changingMark MojoGrimoire.Check.refElement
A getter that returns a reference through a `mut` or `ref` `self` gives
the element itself to an operation that takes its result `mut`: the
operation changes it through the reference, and no setter stores it back.
So does a getter that returns a reference into its index, such as `ref [k]`, when all that
its origin names may change. The call of such a getter is marked when its types are inferred (`changingGetter`).
:::

:::readable MojoGrimoire.Check.copiedField
A fieldwise construction copies a place into a field as a `var` argument is copied, among the getters, when the field holds a struct or a String. A register-passable struct that needs no destruction is read with the plain operands instead, as an `Int` is. So in `P(r, m[r])`, where the getter of `m` changes `r`, the first field holds the old `r`, unless its struct is of that kind.
:::

:::readable MojoGrimoire.Check.LoadOrder MojoGrimoire.Check.LoadOrder.param MojoGrimoire.Check.LoadOrder.rank MojoGrimoire.Check.readsLate MojoGrimoire.Check.LoadOrder.turns MojoGrimoire.Check.LoadOrder.steps MojoGrimoire.Check.LoadOrder.stepAt MojoGrimoire.Check.LoadOrder.step MojoGrimoire.Check.callLoadOrder MojoGrimoire.Check.binaryLoadOrder
A call first loads the deferred getters, builds the literals and copies the values passed to `var` parameters, in argument
order. A fieldwise construction copies the operands of some of its struct fields so (`copiedField`). The other operands follow. Operands that have turns are loaded by them in each of these steps
(`LoadOrder.turns`): a reflected operator loads its right operand first, and
a call whose arguments are given by keyword loads them in the order of its
parameters. So `show([g.n], w[g.n])` builds its
literal before it calls the getter of `w`. A late getter that a call takes `ref` is called before all of these, since its value
needs a temporary (`readsLate`): `rf(xs[0], m[xs])`, where the getter of `m` changes `xs`,
is rejected although `rf` takes its first argument `var`. A one-element literal of `Int`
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
MojoGrimoire.Check.getterOperand 14490735496387549034

MojoGrimoire.Check.literalOperand 9549035697163451555

MojoGrimoire.Check.LoadOrder 10518303427843308888

MojoGrimoire.Check.LoadOrder.param 18104770719399911902

MojoGrimoire.Check.LoadOrder.rank 6421078193269727179

MojoGrimoire.Check.callLoadOrder 9150918679914744102

MojoGrimoire.Check.binaryLoadOrder 1438322049173631093

MojoGrimoire.Check.pendingArgs 4606259565141430666

MojoGrimoire.Check.LoadOrder.steps 3940029690562190355

MojoGrimoire.Check.LoadOrder.step 12746471000364449078

MojoGrimoire.Check.copiedField 13902251506028452572

MojoGrimoire.Check.refElement 15432949809608439029

MojoGrimoire.Check.getterCall 5747933740036637947

MojoGrimoire.Check.LoadOrder.stepAt 9469180403880582470

MojoGrimoire.Check.loadsBack 7873631394826530382

MojoGrimoire.Check.calleeOf? 15703859202840652045

MojoGrimoire.Check.takenInTurn 17265321296838090608

MojoGrimoire.Check.withTurn 4209935399474129208

MojoGrimoire.Check.getterParam 14336680260725663281

MojoGrimoire.Check.argCore 9164368880582826426

MojoGrimoire.Check.ArgTurn 7922268626294258490

MojoGrimoire.Check.argTurn 3445659444124996397

MojoGrimoire.Check.ArgTurn.called 1365717914787464017

MojoGrimoire.Check.argTurns 9921102600947642716

MojoGrimoire.Check.calledArgs 13525463665051891013

MojoGrimoire.Check.setterParams? 8288949114964619254

MojoGrimoire.Check.refGetter 5487071826335855812

MojoGrimoire.Check.storedGetter 7280458199902601687

MojoGrimoire.Check.builtShape 4790642817487379913

MojoGrimoire.Check.builtTurn 10790128046573202978

MojoGrimoire.Check.builtTurn_eq 16143639477156305640

MojoGrimoire.Check.LoadOrder.turns 16489664084334928802

MojoGrimoire.Check.selfElement 7114285299223209708

MojoGrimoire.Check.changingMark 3486285000578347904

MojoGrimoire.Check.readsLate 17306091044133029671
```
