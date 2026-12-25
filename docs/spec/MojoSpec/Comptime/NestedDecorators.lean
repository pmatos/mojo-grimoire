import VersoManual
import MojoGrimoire.Comptime.NestedDecorators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Decorators of a function inside another: readable blocks" =>

:::moduleDocs
:::

A `def` in a block may have decorators before it, each on a line of its own, whether it is a
plain function or a closure:

```
def main():
    var n = 2

    @always_inline
    def add(x: Int) {imm n} -> Int:
        return x + n

    print(add(1))
```

:::readable MojoGrimoire.Comptime.isKnown MojoGrimoire.Comptime.bodyDecorators
*Rule: the same decorators.* They are those of a function at file scope, with the same arguments
and the same errors. The ones that the language knows are checked with the signature of the function, after
the errors of the signature itself.
:::

:::readable MojoGrimoire.Comptime.namesHere MojoGrimoire.Comptime.placedDecorator MojoGrimoire.Comptime.misplaced?
*Rule: names in a decorator.* `@deprecated(use=g)` may name anything that is in scope where the
function stands, but not the function itself. The level in `@inline(e)` is computed at
compile time, so a variable in it is an error. `@export` on a function with parameters in brackets is
`invalidDecorator`.

No other name is a decorator. What the error is follows from what the name stands for there:

- `notCaptured` for the function itself, which cannot name itself;
- the error of a variable where a value of compile time is needed;
- `invalidDecorator` for any other declaration;
- `unknownVariable` for a name that is not declared.
:::

:::readable MojoGrimoire.Comptime.placedHead
*Rule: which error is first.* An unknown decorator is an error after those of the function, its body
included. When there are several, the last one is reported.
:::

```pins

MojoGrimoire.Comptime.isKnown 16571216938817887671

MojoGrimoire.Comptime.bodyDecorators 6770133865998414625

MojoGrimoire.Comptime.namesHere 5028498328614213796

MojoGrimoire.Comptime.placedDecorator 9871101547809327933

MojoGrimoire.Comptime.misplaced? 16365097800883033069

MojoGrimoire.Comptime.placedHead 8828149501081341990
```
