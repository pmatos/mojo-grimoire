import VersoManual
import MojoGrimoire.Parse.ConversionOrder
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When arguments are converted" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.waits MojoGrimoire.Parse.TyEnv.indicesWait MojoGrimoire.Parse.TyEnv.convertsArg MojoGrimoire.Parse.hasConversions MojoGrimoire.Parse.convertsImplicitly
*Rule: arguments come before conversions.* A call evaluates all of its
arguments, in the order of the text, before it converts the first one. Then
it runs the conversions, in the order of its parameters, each in its turn among
what else waits for a turn (see the turns of arguments). So in
`f(e(1), e(2))`, where both arguments convert, both calls of `e` run before
either conversion, and `f(b=e(1), a=e(2))` runs `e(1)` first and converts
the value of `a` first. An operator that calls a method is such a call too: in
`e(1) + e(2)` both calls of `e` run before the left operand converts for a
reflected method. An element of a list or a tuple literal converts as soon
as it is evaluated. Several indices of a subscript convert once all of them are
evaluated. The arguments are also evaluated first when a getter waits
for one of them (see when a field of a subscript is read). The conversion of `None` to
`NoneType` does nothing, so it takes no turn.
:::

:::readable MojoGrimoire.Parse.turnTy MojoGrimoire.Parse.seesTurns MojoGrimoire.Parse.OperandStep MojoGrimoire.Parse.TyEnv.madeArg MojoGrimoire.Parse.TyEnv.inferredArgs MojoGrimoire.Parse.TyEnv.argumentSteps MojoGrimoire.Parse.TyEnv.listSteps
*Rule: the turns of arguments.* A call takes its arguments in two rounds. In
the first, everything that stands in the arguments and calls something is
evaluated, in the order of the text, inside literals too. In the second, each
argument is made in the turn of its parameter:

- a place is copied, or moved at its last use, into a `var` parameter;
- a value is converted, one that becomes an optional value included;
- a list literal reads, converts and holds its elements, one after another;
- a tuple of places is made, and so is a dictionary or a set, which converts its elements. For a parameter of
  the type `Error` a dictionary has its own type, and becomes text after that.

So `f(a, [b, mk()], 1)`, with a `var` parameter first and a conversion last,
calls `mk`, copies `a`, copies `b` for the list and then converts `1`. A
program sees the turns when one of its structs has a destructor, or an initializer that
converts, copies or moves.
:::

:::readable MojoGrimoire.Parse.TyEnv.tupleOfPlaces
*Definition: a tuple of places.* A tuple literal waits for its turn when each of
its elements is a place that may change, a list literal, or a tuple of
this kind. Any other tuple is made in the first round, as soon as its
elements are evaluated: one that holds a call, a constant or a transfer, and
one that holds a borrowed value that cannot change, such as a `read` parameter.
In `f(a, (b, c))` the tuple copies `b` and `c` after `a` is copied, and in
`f(a, (b, 1))` it copies `b` before that.
:::

:::readable MojoGrimoire.Parse.TyEnv.elementSteps MojoGrimoire.Parse.TyEnv.elementsTurn MojoGrimoire.Parse.TyEnv.elementsWait
*Rule: the turns of elements.* A literal takes its elements in the same two
rounds. When the type of an element is known before the literal is read, from the
type of a variable for example, an element that is a list literal is made
before the literal reads any other element.
:::

:::readable MojoGrimoire.Parse.TyEnv.acts MojoGrimoire.Parse.TyEnv.madeEarly MojoGrimoire.Parse.comesFirst MojoGrimoire.Parse.TyEnv.takesTurns MojoGrimoire.Parse.turnsBefore
*Definition: operands out of turn.* The turns matter when an operand that
is made in the second round stands before one that calls something in the first,
or after one that is copied, moved or built in the second. A list literal
made before a later argument also dies after it, since what a call makes for
itself dies in the reverse of the order in which it was made. What stands before
the last operand that is made in its turn is then taken before it, each in its
own turn.
:::

:::readable MojoGrimoire.Parse.constantTurns
*Rule: constants come after conversions.* The constants among the arguments and
the default values are made once every other argument is evaluated and
converted, in the order of their parameters. In `f(1, N, 6)`, where `1` and `6`
convert, both conversions come before the value of `N` is made, and that value
dies first.
:::

:::readable MojoGrimoire.Parse.TyEnv.storedAs MojoGrimoire.Parse.TyEnv.convertsIndex
*Rule: storing a converted value.* In `q[i] = v`, where a struct has a getter
and a setter, `v` first takes the type that the getter gives. Then the setter
is called, which converts its arguments in order. When both give and take a
struct `C`, `v` is converted before `i`, and before each of several indices. When the getter gives an
$`\mathsf{Int}`, `v` must be one, and is converted to `C` after `i`:
`q[i] = C(4)` is then $`\mathsf{typeMismatch}`. An index that the getter takes by `ref` is different: it is
converted in its turn, before `v`.
:::

:::readable MojoGrimoire.Parse.TyEnv.bracesHold? MojoGrimoire.Parse.holdsBraces
*Rule: braces are made late.* What braces hold runs in the order of the text, among the other
arguments. The value of the struct is then made in the order of the parameters, with the
conversions.
:::

```pins
MojoGrimoire.Parse.TyEnv.waits 5601213441502779106

MojoGrimoire.Parse.turnTy 17834225037454237570

MojoGrimoire.Parse.TyEnv.convertsArg 8715278270191249173

MojoGrimoire.Parse.hasConversions 8390402896031042719

MojoGrimoire.Parse.convertsImplicitly 8482793574556429847

MojoGrimoire.Parse.TyEnv.storedAs 2452951204790154506

MojoGrimoire.Parse.constantTurns 5316265460817126126

MojoGrimoire.Parse.TyEnv.indicesWait 8762907370735656637

MojoGrimoire.Parse.seesTurns 7157104569875032312

MojoGrimoire.Parse.OperandStep 5142100742891285317

MojoGrimoire.Parse.TyEnv.madeArg 5257833033902486572

MojoGrimoire.Parse.TyEnv.inferredArgs 3492223441750184631

MojoGrimoire.Parse.TyEnv.argumentSteps 8889210102687682182

MojoGrimoire.Parse.TyEnv.listSteps 18243938227454578616

MojoGrimoire.Parse.TyEnv.tupleOfPlaces 18283724578285732453

MojoGrimoire.Parse.TyEnv.elementSteps 3782296170113427236

MojoGrimoire.Parse.TyEnv.elementsTurn 15658058172502897127

MojoGrimoire.Parse.TyEnv.elementsWait 14892097311186469934

MojoGrimoire.Parse.TyEnv.acts 16232692720788193386

MojoGrimoire.Parse.TyEnv.madeEarly 14124981665078726940

MojoGrimoire.Parse.comesFirst 8630735810498477449

MojoGrimoire.Parse.TyEnv.takesTurns 2041410126780844885

MojoGrimoire.Parse.turnsBefore 10864709380014259511

MojoGrimoire.Parse.TyEnv.bracesHold? 6613019979212173373

MojoGrimoire.Parse.holdsBraces 15774544106268592364

MojoGrimoire.Parse.TyEnv.convertsIndex 15414140978243133012
```
