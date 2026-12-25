import VersoManual
import MojoGrimoire.Parse.OpenConversions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conversions by initializers with brackets: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.openInitsKey MojoGrimoire.Parse.openInitPlace MojoGrimoire.Parse.openInitEntry MojoGrimoire.Parse.refusedEntry
*Definition: what is known of such an initializer.* An `@implicit` initializer with parameters
in brackets converts either every type that has the traits of its one parameter, as
`def __init__[A: Writable](out self, x: A)` does, or the types that a call of it accepts.
:::

:::readable MojoGrimoire.Parse.convertMark MojoGrimoire.Parse.hasBounds MojoGrimoire.Parse.openConversion?
*Rule: which types convert.* When no initializer without brackets takes the type of the value,
the one initializer with brackets that takes it converts the value. When two of them take it,
nothing converts it, even if one of them is more special. The value `None` does not count as
`Writable` here.
:::

:::readable MojoGrimoire.Parse.takesListLiteral MojoGrimoire.Parse.literalChooses
*Rule: a list literal converts to no struct.* `[1, 2]` where the struct `S` is expected is an
error. It is `noMatchingInit` when one `@implicit` initializer of `S` would take the literal: as a
list, as an array, as a number when it has one element, or as a type with the right traits. It is
`typeMismatch` when none does, or two with brackets do:

```
struct S:
    @implicit
    def __init__(out self, x: List[Int]): pass

var s: S = [1]              # error
var t: S = List[Int](1)
```
:::

:::readable MojoGrimoire.Parse.askedBy MojoGrimoire.Parse.Stmt.ownConversions MojoGrimoire.Parse.Stmt.conversions MojoGrimoire.Parse.Stmt.blockConversions MojoGrimoire.Parse.askedConversions
*Definition: the conversions that a program needs.* They are those in the bodies of its functions
and of the members of its structs, each a struct and the type of a value.
:::

```pins
MojoGrimoire.Parse.openInitsKey 3361527316010837996

MojoGrimoire.Parse.openInitPlace 7872100637472476886

MojoGrimoire.Parse.openInitEntry 14927575472611098156

MojoGrimoire.Parse.refusedEntry 5564982175502079931

MojoGrimoire.Parse.convertMark 3777080462793988499

MojoGrimoire.Parse.hasBounds 9344228168501429467

MojoGrimoire.Parse.openConversion? 9285120323761164482

MojoGrimoire.Parse.takesListLiteral 11961795811112062714

MojoGrimoire.Parse.literalChooses 9307071736773333489

MojoGrimoire.Parse.askedBy 2537436033583387847

MojoGrimoire.Parse.Stmt.ownConversions 15497536777513523128

MojoGrimoire.Parse.Stmt.conversions 17281939455294186323

MojoGrimoire.Parse.Stmt.blockConversions 251669267162880430

MojoGrimoire.Parse.askedConversions 11812036846307920591
```
