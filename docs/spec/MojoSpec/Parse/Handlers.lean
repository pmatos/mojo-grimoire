import VersoManual
import MojoGrimoire.Parse.Handlers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Handlers and raise: readable blocks" =>

:::moduleDocs
:::

How inference gives each error of a `try` to a handler.

:::readable MojoGrimoire.Parse.raiseStmts MojoGrimoire.Parse.hiddenError MojoGrimoire.Parse.misraised
*Rule: `raise`.* `raise v` makes the error in its place and leaves. In a
function that raises $`u`, outside every `try`, `v` must have the type $`u` or
convert to it. This holds for every call that raises too, also in code that
cannot be reached, and is otherwise a `typeMismatch`, before the error of a type
that cannot be copied. So is `raise Int`, the name of a type. `raise v^` moves
the error, and `raise v` of a variable copies it. A bare `raise` in a handler
raises the handler's variable, as it is then, with its own type. `raise .c` names a
member of the type that the function raises, or of `Error`, which has none of them
(`unknownAttribute`). In the body of a `try` nothing says what type a value is to have:
`raise .c` is `caseWithoutType` there, and `raise {}` and `raise []` are `invalidType`. Where nothing can be
raised, in a function that `raises Never`, `raise f()` with a call that never returns is just that
call.

Outside every `try` a literal of a list, a set or a dictionary, or a comprehension, is made as a value of the type $`u`
(`takesErrorType`). `Error` has no initializer for a list or a dictionary, so `raise [1]` is
`noMatchingInit`, though `raise xs` with a list `xs` raises its text. `raise {1, 2}` raises
the error `Error(1, 2)`. In a `try` the
literal has its own type, there a set. The name of a function has none that an error can be made of
there: `raise f` is `noMatchingInit` in a `try`, and `typeMismatch` outside.
:::

:::readable MojoGrimoire.Parse.Handler MojoGrimoire.Parse.handledTry MojoGrimoire.Parse.chooseHandler MojoGrimoire.Parse.unmarked MojoGrimoire.Parse.unmarkedStmt
*Rule: which handler takes an error.* Each type of error that the body can raise
goes to the first handler, in the order of the text, that has this type or one
that the error converts to. `except Error as e` therefore takes everything that
can be written, and a handler for the rest takes all that is left. The types
that no handler takes are `unhandledError`, also in a function that raises:
they do not pass through. An error that the text of the body can raise, and the code
that runs cannot, gives a handler its type like any other, but it does not
reach the handler. The type errors of a `try` come in this order: its
body, a missing common type, its handlers, the types without a handler, and then
its `else`.
:::

:::readable MojoGrimoire.Parse.Handler.block MojoGrimoire.Parse.takeError MojoGrimoire.Parse.takenError
*Rule: the variable of a handler.* The handler owns its error. The conversion to
the handler's type runs before anything else in it. A converted error that
nothing reads dies before the error that it was made from, and one that is read
dies after it. A handler that no type of
error can reach, while the body raises others, has a variable without a value:

```
try:
    f()  # raises EA
except EA:
    pass
except EB as e:
    print(e)  # uninitializedUse
```

When the body raises nothing at all, a use of `e` is accepted.
:::

:::readable MojoGrimoire.Parse.retargeted MojoGrimoire.Parse.retargetedStmt MojoGrimoire.Parse.raiseAs MojoGrimoire.Parse.movesLoudly MojoGrimoire.Parse.finallyTry
*Rule: where an error is made.* In the body of a `try`, a `raise` converts its
error at once to the type of the handler that takes it. The first error of a
type, in the order of the text, is made in the place where the handler finds it.
Each later `raise` of that type moves its error there, which a move initializer
of the program can show. An error that a call raises does not move, and neither
does one that leaves a function outside every `try`. An error moves once when it
passes a `finally` that has no handlers beside it. Where the expression after `raise` is a call that
never returns, as in `raise exit(1)`, the statement is only that call.
:::

```pins
MojoGrimoire.Parse.raiseStmts 14383862114838154848

MojoGrimoire.Parse.hiddenError 17644026412473531926

MojoGrimoire.Parse.misraised 6983632616224795438

MojoGrimoire.Parse.Handler 15370264376062841029

MojoGrimoire.Parse.handledTry 10104691886011814848

MojoGrimoire.Parse.chooseHandler 9509855769656109399

MojoGrimoire.Parse.Handler.block 16038130163142500011

MojoGrimoire.Parse.takeError 10767532842384869454

MojoGrimoire.Parse.takenError 8434937244955592149

MojoGrimoire.Parse.retargeted 8946843200572123169

MojoGrimoire.Parse.retargetedStmt 16914902762522539235

MojoGrimoire.Parse.raiseAs 17045471364022010511

MojoGrimoire.Parse.movesLoudly 2914294288469698673

MojoGrimoire.Parse.finallyTry 3632764626000987439

MojoGrimoire.Parse.unmarked 7152916688992025608

MojoGrimoire.Parse.unmarkedStmt 8447615362959013539
```
