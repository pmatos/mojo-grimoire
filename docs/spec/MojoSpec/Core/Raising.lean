import VersoManual
import MojoGrimoire.Core.Raising
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Types of errors: readable blocks" =>

:::moduleDocs
:::

A function says after its parameters whether it raises, and what.

:::readable MojoGrimoire.Core.Raising MojoGrimoire.Core.errorType MojoGrimoire.Core.neverType MojoGrimoire.Core.Raising.any MojoGrimoire.Core.Raising.written MojoGrimoire.Core.Raising.type MojoGrimoire.Core.Raising.map MojoGrimoire.Core.Raising.effect MojoGrimoire.Core.Raising.ofEffect MojoGrimoire.Core.FnParams.raised MojoGrimoire.Core.FnParams.raising MojoGrimoire.Core.FnParams.unraised MojoGrimoire.Core.Raising.fnTy MojoGrimoire.Core.Raising.ofFnTy MojoGrimoire.Core.Raising.errors MojoGrimoire.Core.Ty.callRaises
*Definition: what a function raises.* `raises X` raises values of the type
`X`, which may be any one concrete type. `raises` alone is `raises Error`. A
function that raises `Never`, the type without values, does not raise, and may
be called where nothing may be raised. The type of a function says the same: that it
raises `Error`, a type that it names, or nothing, or that it follows the conventions
of C.
:::

:::readable MojoGrimoire.Core.builtinErrorType
*The library's `Error`.* A program may declare a struct `Error` of its own. The
library's keeps a name of its own while a program runs, so that a handler tells
one from the other.
:::

:::readable MojoGrimoire.Core.exceptCall MojoGrimoire.Core.catchCall MojoGrimoire.Core.caughtCall MojoGrimoire.Core.throwCall MojoGrimoire.Core.raiseCallee MojoGrimoire.Core.raisingCallee MojoGrimoire.Core.typeOperand MojoGrimoire.Core.operandTypes
*Definition: the steps of handling an error.* Four steps, with names that no
program can write, say what happens to an error. `$except` stands at the head of
each handler as written and holds its type. `$catch` tests whether the current
error has one of the types that it holds. `$caught` is the current error, given
to a handler. `$throw` raises the value of a variable. `$raise` is a `raise` that
makes an `Error`.
:::

:::readable MojoGrimoire.Core.unhandledCall MojoGrimoire.Core.noCommonCall MojoGrimoire.Core.misraisedCall
*Definition: errors that find no place.* Three marks each stand where a program
is rejected: for the types that no handler of a `try` takes, for two types with
nothing in common in the handler for the rest, and for an error that does not
convert to what its function raises.
:::

:::readable MojoGrimoire.Core.mayRaiseCall
*Definition: errors by the text alone.* A mark in the body of a `try` keeps the types of
errors that the text of the body can raise and that the run cannot, such as those of
a branch of a `comptime if` that is not chosen. The handlers count them.
:::

:::readable MojoGrimoire.Core.convertName
*Definition: the name of a conversion.* An error that leaves a function is
converted by a hidden function, one for each pair of types.
:::

```pins
MojoGrimoire.Core.Raising 1957777170412928163

MojoGrimoire.Core.errorType 12281704423968447084

MojoGrimoire.Core.neverType 7598631540094631989

MojoGrimoire.Core.Raising.any 8492280089693945468

MojoGrimoire.Core.Raising.type 10545064814031261832

MojoGrimoire.Core.Raising.map 1433191812941810554

MojoGrimoire.Core.builtinErrorType 16859242058662469045

MojoGrimoire.Core.exceptCall 202604515731997534

MojoGrimoire.Core.catchCall 16394747779202003993

MojoGrimoire.Core.caughtCall 8509821313637572878

MojoGrimoire.Core.throwCall 157804273185420264

MojoGrimoire.Core.raiseCallee 9749979178297270510

MojoGrimoire.Core.raisingCallee 361028901076060012

MojoGrimoire.Core.typeOperand 549603569647767434

MojoGrimoire.Core.operandTypes 3911208481852052519

MojoGrimoire.Core.unhandledCall 7181735723680157406

MojoGrimoire.Core.noCommonCall 7863797740464649719

MojoGrimoire.Core.misraisedCall 12703498388675035934

MojoGrimoire.Core.mayRaiseCall 7840010428413552858

MojoGrimoire.Core.convertName 1108987965703693758

MojoGrimoire.Core.Raising.written 4056141243903603366

MojoGrimoire.Core.Raising.effect 5347673603389162447

MojoGrimoire.Core.Raising.ofEffect 14039173255739

MojoGrimoire.Core.Raising.fnTy 17932500327744510503

MojoGrimoire.Core.Raising.ofFnTy 10590983812571918025

MojoGrimoire.Core.Raising.errors 12880732552186569413

MojoGrimoire.Core.Ty.callRaises 3142844817957788993

MojoGrimoire.Core.FnParams.raised 6767173967344350313

MojoGrimoire.Core.FnParams.raising 7030903222230842450

MojoGrimoire.Core.FnParams.unraised 11989700457794337424
```
