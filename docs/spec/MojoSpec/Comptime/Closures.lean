import VersoManual
import MojoGrimoire.Comptime.Closures
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Functions inside functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.nextNumber MojoGrimoire.Comptime.typeName MojoGrimoire.Comptime.paramFor MojoGrimoire.Comptime.innerNames
*Rule: the names in the body.* A function inside another sees the names of the
file and the constants and the types around it. Of the variables around it, a
closure sees those that it captures, and a plain function none: to use any other
one is `notCaptured`. So is a call of itself.
:::

:::readable MojoGrimoire.Comptime.asFree MojoGrimoire.Comptime.addHeadCopy MojoGrimoire.Comptime.inOrder MojoGrimoire.Comptime.checkedParams MojoGrimoire.Comptime.addHead
*Rule: where it is checked.* The body is checked where the `def` stands, called or
not, after the statements before it and before those after it. A function inside
another may have parameters in brackets, and a `where`, as any function has.
:::

:::readable MojoGrimoire.Comptime.lambdaBody
*Rule: the result of a `lambda`.* `lambda (a: Int) -> Int: e` gives the value of
`e`. Without `->` the result has the type of `e`, and there is none when `e` has
none. `x = e` may stand there instead of an expression.
:::

:::readable MojoGrimoire.Comptime.declarePlain
*Rule: plain functions.* A `def` without a capture list, or with `{}`, is an
ordinary function that only the rest of its block can name. It can be overloaded
by another one of the block, and used as a value of its `thin` type. Two with one
name and one signature inside one function are `duplicate`.
:::

:::readable MojoGrimoire.Comptime.Taken MojoGrimoire.Comptime.addTaken MojoGrimoire.Comptime.takenBy
*Definition: what a closure refers to.* It refers to what it captures by `imm`,
`mut` or `ref`, and to what the closures that it captures refer to, each variable
once. It changes a variable when one of them does. Its own body may still not
change what it captures by `imm`, though a closure in it does.
:::

:::readable MojoGrimoire.Comptime.closureInit MojoGrimoire.Comptime.declareClosure
*Definition: closures.* A `def` with a capture list makes a value: a struct whose
fields are its `var` captures, and whose call runs the body. In the body a field
is a part of the closure, and what the closure refers to is a parameter. It can be
copied implicitly when each field can. When each field is `Copyable` so is the
closure, but only a function that takes it with that bound can copy it: the
closure itself has no method `copy`. Its copies refer to the same variables.
A closure is made in these steps:

- what `var x` captures is passed as to a `var` parameter: `x` itself at its last
  use, and else a copy;
- each field is made, in order, by a copy of what was passed, or by a move for
  `var x^`;
- what was passed dies, the last one first.
:::

:::readable MojoGrimoire.Comptime.usesFor MojoGrimoire.Comptime.declareUnused
*Rule: a closure that nothing uses.* It is made all the same, and dies before what
was passed for its copies.
:::

:::readable MojoGrimoire.Comptime.loopOf MojoGrimoire.Comptime.Read MojoGrimoire.Comptime.makeClosure
*Rule: a `def` in a block.* The closure is made each time that the `def` is
reached, and stands in a variable with the name of the `def`, which no other name
of the block may have. Each variable that it captures needs a value there. The
variable of a loop over a range counts the rounds by itself: a closure that
captures it by `mut` changes a copy of the round.
:::

```pins

MojoGrimoire.Comptime.nextNumber 5329281158763101455

MojoGrimoire.Comptime.typeName 16823587165906650300

MojoGrimoire.Comptime.paramFor 3293596612488652

MojoGrimoire.Comptime.innerNames 8949165645728300569

MojoGrimoire.Comptime.asFree 15031578099385284852

MojoGrimoire.Comptime.inOrder 345434103306666821

MojoGrimoire.Comptime.checkedParams 11249383182772169914

MojoGrimoire.Comptime.addHead 17408732111478807941

MojoGrimoire.Comptime.lambdaBody 2541295190414095150

MojoGrimoire.Comptime.declarePlain 7987252239806646148

MojoGrimoire.Comptime.Taken 1967776556474569356

MojoGrimoire.Comptime.addTaken 14400281829507987037

MojoGrimoire.Comptime.takenBy 7734564553379544954

MojoGrimoire.Comptime.closureInit 1997320442335964163

MojoGrimoire.Comptime.declareClosure 8558441667633033900

MojoGrimoire.Comptime.usesFor 12580651421088989288

MojoGrimoire.Comptime.declareUnused 7583215116004790686

MojoGrimoire.Comptime.loopOf 10270253286626401182

MojoGrimoire.Comptime.Read 8005683075298439364

MojoGrimoire.Comptime.makeClosure 4461273490877787087

MojoGrimoire.Comptime.addHeadCopy 17778586394612014383
```
