import VersoManual
import MojoGrimoire.Parse.Hoist
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Operands evaluated before their operation" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.BodyScope.hoist MojoGrimoire.Parse.BodyScope.hoistAll MojoGrimoire.Parse.BodyScope.hoistPlace MojoGrimoire.Parse.BodyScope.save MojoGrimoire.Parse.BodyScope.beforeConversions MojoGrimoire.Parse.BodyScope.lowerCall MojoGrimoire.Parse.inParamOrder MojoGrimoire.Parse.BodyScope.lowerOperands
*Rule: what comes before an operation.* The operands on the left of a
conditional run their calls, and find the elements that they name, before
its condition. The places that they name are read later, once the operation
itself runs. So in `f(g(), x, a if c else b)` the call `g()` comes before
`c`, and the value of `x` is the one that it has after the arm. The arguments
of a call are evaluated in the same way before one of them converts, when a
later one does something, or when they stand in another order than the
parameters: what is left of the call then follows the parameters, with the
constants last. The operands of an operator are the arguments of the method that
it calls. In all these cases the getter of a struct that has a setter too is called with the
operation, and any other getter in its turn, as a call. An element of a list
in a field of a subscript, as in `s[i].xs[j]`, is found in its turn, which
calls the getter. A call that gives a pointer to one of its values keeps that
value first (`BodyScope.keepValues`).
:::

:::readable MojoGrimoire.Parse.BodyScope.keepPlace MojoGrimoire.Parse.BodyScope.keepValue MojoGrimoire.Parse.BodyScope.keepValues MojoGrimoire.Parse.BodyScope.loadKept MojoGrimoire.Parse.BodyScope.keepMethod
*Rule: values that a pointer keeps.* When a call returns a pointer to an
argument that no variable holds, or `Pointer(to=e)` is made of such a value, the
statement first puts the value in a hidden variable. The arguments before it are
evaluated before it. For a subscript `h[i]` of a struct that also has a setter,
the value is made when the operation calls its getters: every argument is
evaluated first, and then each getter is called in its turn.
:::

:::readable MojoGrimoire.Parse.BodyScope.hoistBefore
*Rule: an element read before a comprehension.* In `print(xs[1], [xs.pop() for i in r])` the element `xs[1]` is found
before the loop runs, and the call reads it after. So a loop that changes the list ends the reference, and the
statement is `invalidatedReference`, as with a call `f(xs)` that takes `mut xs`. A loop over `enumerate(xs)`
counts as such a change, and one over `xs`, `zip(xs, ys)` or `reversed(xs)` does not.
:::

:::readable MojoGrimoire.Parse.BodyScope.beforeGetters MojoGrimoire.Parse.BodyScope.loadFirst MojoGrimoire.Parse.BodyScope.loadElems MojoGrimoire.Parse.BodyScope.loadLiteral MojoGrimoire.Parse.BodyScope.loadTuple
*Rule: the operands of an operation that calls getters.* Once every operand
is evaluated, the operation takes them in the order of its parameters. At its
turn, a subscript `s[i]` calls its getter, a field `s[i].f` calls the getter
and refers to the field, a `var` parameter copies a place, and a literal is
made. The fields are read last, when the operation runs. A literal takes its
elements in the same two steps: the places and the getters in their turn, and
then the fields of what the getters gave, in their order. What a getter gave dies as
soon as the last of its fields is read, before the next element is. What a call takes
before a later argument that is made in its turn is taken in the same way.
:::

:::readable MojoGrimoire.Parse.BodyScope.hoistTurned
*Rule: keywords of the standard library out of order.* The arguments of
`s.replace(new=f(), old=g())` are evaluated in the order of the text, each to a
value of its own, and then given to the parameters.
:::

:::readable MojoGrimoire.Parse.BodyScope.hoistMade MojoGrimoire.Parse.BodyScope.hoistArgs MojoGrimoire.Parse.BodyScope.elementTurns
*Rule: what is made in the first round.* A tuple that is no tuple of places is
made as soon as its elements are evaluated, and so is one that stands in a list
literal. A list literal that is an element of a literal whose type is known is
made at the same time. Beside such a list literal, a subscript whose struct has a setter too is a
value: in `[q[0], [x]]` the getter of `q` runs before `x` is read. The elements of a literal that
come before one made in its turn are read before that.
:::

:::readable MojoGrimoire.Parse.BodyScope.ownsRight MojoGrimoire.Parse.BodyScope.twoUses
*Rule: evaluating a chain of comparisons.* The statement that holds
`a < b < c < d` compares `a` and `b` first, and each other pair only when the
comparison before it is true:
```
var h = a < b
var m = b
if h:
    h = m < c
    if h:
        h = c < d
```

The second operand becomes a value of its own right after the first
comparison. Each later operand is only borrowed by its two comparisons.
A getter whose place also has a setter runs for each comparison that reads it,
with the index that it had. A comparison may take its right operand `var`. It
copies a place then, but a value, or `b^`, moves into it and leaves nothing for the
next comparison: `uninitializedUse`. A list literal that is the
second operand, as in `xs == [1] == ys`, is an array for the next comparison.

Every comparison but the last needs a truth value. All of them give one type,
which is passed by value, and the first may not raise.
:::

:::readable MojoGrimoire.Parse.BodyScope.beside
*Rule: a member of the expected type in a chain of comparisons.* In `.MIN < x < .MAX` each
operand of the form `.a` is a member of the type that its neighbour has for the comparison.
:::

```pins
MojoGrimoire.Parse.BodyScope.keepPlace 12010859841681147171

MojoGrimoire.Parse.BodyScope.keepValues 9438502034259146932

MojoGrimoire.Parse.BodyScope.keepValue 10107270070184564543

MojoGrimoire.Parse.BodyScope.loadKept 10170081699583521170

MojoGrimoire.Parse.BodyScope.keepMethod 12724316252239018290

MojoGrimoire.Parse.BodyScope.hoist 7945801396212377702

MojoGrimoire.Parse.BodyScope.hoistAll 15250866209090071352

MojoGrimoire.Parse.BodyScope.hoistPlace 11396264325398189585

MojoGrimoire.Parse.BodyScope.save 8539118517495995550

MojoGrimoire.Parse.BodyScope.beforeConversions 2668122307177412244

MojoGrimoire.Parse.BodyScope.lowerCall 8461387955412024092

MojoGrimoire.Parse.BodyScope.lowerOperands 17272846114302600513

MojoGrimoire.Parse.BodyScope.beforeGetters 9624427491007572453

MojoGrimoire.Parse.BodyScope.loadFirst 13522593823283160467

MojoGrimoire.Parse.BodyScope.loadElems 11130960099935484265

MojoGrimoire.Parse.BodyScope.loadLiteral 11619907000478222592

MojoGrimoire.Parse.inParamOrder 14670492378232981562

MojoGrimoire.Parse.BodyScope.loadTuple 4811843000029068583

MojoGrimoire.Parse.BodyScope.twoUses 8540445712881990720

MojoGrimoire.Parse.BodyScope.beside 17488416519611677053

MojoGrimoire.Parse.BodyScope.hoistMade 17710134121863428911

MojoGrimoire.Parse.BodyScope.hoistArgs 14002720062541831791

MojoGrimoire.Parse.BodyScope.elementTurns 317438398842547150

MojoGrimoire.Parse.BodyScope.hoistTurned 8222457335759113337

MojoGrimoire.Parse.BodyScope.ownsRight 12458175747549713475

MojoGrimoire.Parse.BodyScope.hoistBefore 938398380232442457
```
