import VersoManual
import MojoGrimoire.Check.RivalInits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers beside those that copy or move: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.rivalParam? MojoGrimoire.Check.ambiguousInit
*Rule: two initializers that fit alike.* The struct below has two initializers that take one argument
named `copy`:

```
struct S(Copyable):
    var n: Int

    def __init__(out self, *, copy: Self, extra: Int = 1):
        self.n = copy.n + extra
```

One is its own, whose `extra` has a default value, and `Copyable` gives the other. `S(copy=a)` is an
ambiguous call. The same holds for `move` in a struct that is `Movable`.
:::

:::readable MojoGrimoire.Check.heldTy MojoGrimoire.Check.movesTwice MojoGrimoire.Check.anyMovesTwice MojoGrimoire.Check.checkMoves
*Rule: moves that are ambiguous.* `var b = a^`, `b = a^` and `return a^` run the initializer that takes
`move`. If two fit, the statement is an ambiguous call. In a function with a type parameter `T`,
the trait of `T` names the initializer, so there a move of a `T` is none. An initializer of an extension counts
only where the body sees that extension.
:::

:::readable MojoGrimoire.Check.checkFieldInits
*Rule: fields whose moves are ambiguous.* An initializer that a struct does not write copies or moves each
field. If this is ambiguous for the type of one field, the struct is rejected, also when nothing copies or moves it.
:::

```pins
MojoGrimoire.Check.rivalParam? 5184319995829518353

MojoGrimoire.Check.ambiguousInit 4015679299693955463

MojoGrimoire.Check.heldTy 6399767216394681083

MojoGrimoire.Check.movesTwice 13457075266254753014

MojoGrimoire.Check.anyMovesTwice 17843006539222499019

MojoGrimoire.Check.checkMoves 4075065043492044846

MojoGrimoire.Check.checkFieldInits 13285127612590261730
```
