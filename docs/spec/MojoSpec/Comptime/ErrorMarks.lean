import VersoManual
import MojoGrimoire.Comptime.ErrorMarks
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Errors that the text of a body can raise" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.armMarks MojoGrimoire.Comptime.armError? MojoGrimoire.Comptime.errorMarks MojoGrimoire.Comptime.Stmt.callsLeft MojoGrimoire.Comptime.Stmt.blockCallsLeft
*Rule: errors in a branch that is not chosen.* The errors that the body of a `try`
can raise are those of its text, so each branch of a `comptime if` in it counts,
also one that is not chosen. An error that a `try` inside of the branch handles does
not. So

```
try:
    comptime if False:
        raise EB("x")
    raise EA(1)
except e:
    print(e.n)  # unknownAttribute
```

has a handler for `EA` and `EB`, whose `e` is an `Error` when neither converts to the
other. A type that only such a branch raises needs a handler too, or it is
`unhandledError`. Nothing reaches a handler for such a type alone.
:::

:::readable MojoGrimoire.Comptime.boundMarks MojoGrimoire.Comptime.boundError? MojoGrimoire.Comptime.Stmt.ownCalls MojoGrimoire.Comptime.Place.callsMade MojoGrimoire.Comptime.Expr.callsMade MojoGrimoire.Comptime.Expr.listCallsMade
*Rule: errors that a bound declares.* A call of what the bound of a type parameter
asks for raises what the bound says. This holds in a function with parameters of other kinds too,
for a closure and for a method alike, whatever the function or the method given
raises.
:::

```pins

MojoGrimoire.Comptime.armMarks 17490219059738487699

MojoGrimoire.Comptime.armError? 13415094320533797264

MojoGrimoire.Comptime.errorMarks 13076710734897376997

MojoGrimoire.Comptime.Stmt.callsLeft 11752864862980035895

MojoGrimoire.Comptime.Stmt.blockCallsLeft 17620406508358571654

MojoGrimoire.Comptime.boundMarks 9688355690682001039

MojoGrimoire.Comptime.boundError? 16050471868358054987

MojoGrimoire.Comptime.Stmt.ownCalls 9786418532807457658

MojoGrimoire.Comptime.Place.callsMade 10128539378191094363

MojoGrimoire.Comptime.Expr.callsMade 9874915430007186805

MojoGrimoire.Comptime.Expr.listCallsMade 16399090309574790843
```
