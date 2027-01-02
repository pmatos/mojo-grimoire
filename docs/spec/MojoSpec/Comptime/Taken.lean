import VersoManual
import MojoGrimoire.Comptime.Taken
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a closure refers to: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.typeName MojoGrimoire.Comptime.resultOf MojoGrimoire.Comptime.paramFor MojoGrimoire.Comptime.hiddenFor
*Definition: names of captures.* Each variable that a closure captures has a name in
it, which is that of the variable, and a name for its type. Where one of the captures is a pointer, the parameters
for what the closure refers to have names of their own. The result of a `lambda` whose type may name a parameter in brackets is `type_of(e)`, for its expression `e`.
:::

:::readable MojoGrimoire.Comptime.Taken MojoGrimoire.Comptime.addTaken MojoGrimoire.Comptime.takenBy
*Definition: what a closure refers to.* It refers to what it captures by `imm`,
`mut` or `ref`, and to what the closures that it captures refer to, each variable
once. A closure that owns all that it captured refers to nothing, so another one may take it as any
value. It changes a variable when one of them does. Its own body may still not
change what it captures by `imm`, though a closure in it does. A parameter that is no
place in memory (`isPassedByValue`) is passed on as a value.
:::

:::readable MojoGrimoire.Comptime.heldReferenceDecl MojoGrimoire.Comptime.declareHeldReference
*Rule: a captured reference seen from outside.* For a variable `x` that the closure `f`
refers to, `f.x` is the reference itself and not the value of `x`. Its type,
`ref[x] T`, is none of `T`: a value of it can be bound to a name, copied and put in a
list, but it has no member and no operator, and converts to no other type.
:::

```pins
MojoGrimoire.Comptime.typeName 16823587165906650300
MojoGrimoire.Comptime.resultOf 6855757192430835549

MojoGrimoire.Comptime.paramFor 3293596612488652

MojoGrimoire.Comptime.Taken 1967776556474569356

MojoGrimoire.Comptime.addTaken 14400281829507987037

MojoGrimoire.Comptime.takenBy 7003607150982214101

MojoGrimoire.Comptime.heldReferenceDecl 15773024202309112172

MojoGrimoire.Comptime.declareHeldReference 15662228623446794583

MojoGrimoire.Comptime.hiddenFor 14310487470030453145
```
