import VersoManual
import MojoGrimoire.Parse.Raised
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a statement can raise: readable blocks" =>

:::moduleDocs
:::

The types of the errors that a part of a function can raise, and how one type
of error becomes another.

:::readable MojoGrimoire.Parse.errorsOf MojoGrimoire.Parse.callErrors MojoGrimoire.Parse.methodErrors MojoGrimoire.Parse.exprErrors MojoGrimoire.Parse.listErrors MojoGrimoire.Parse.placeErrors MojoGrimoire.Parse.stmtErrors MojoGrimoire.Parse.blockErrors MojoGrimoire.Parse.distinctTypes
*Rule: what the body of a `try` can raise.* It is the type of every `raise` and
of every call that raises and is written in it, in the order of the text. A
`raise` that comes after another one counts, and so does one in a loop that
never runs. One in `if False:` does not. The body of an inner `try` with handlers
adds nothing, since each of its errors has a handler, but its `else` and its
handlers do. An error of a branch of a `comptime if`
or of a bound counts even where the code that runs cannot raise it. A `try` that has only a `finally` passes on the errors of its body,
each with its own type, and adds those of its cleanup. `next(r)` raises
`StopIteration`.
:::

:::readable MojoGrimoire.Parse.convertedError? MojoGrimoire.Parse.errorFits
*Rule: the conversion of an error.* An error of the type $`t` becomes one of the
type $`u` when $`t` converts to $`u` implicitly. Any type that can be written
converts to `Error`, which keeps its text. `Error` converts to another type only
by an initializer of that type.
:::

:::readable MojoGrimoire.Parse.takesErrorType
*Definition: literals that are raised.* A literal of a list, a set or a dictionary, and a
comprehension, are made as values of the type of error that a function raises.
:::

:::readable MojoGrimoire.Parse.commonError MojoGrimoire.Parse.restError
*Rule: one type for several errors.* The handler for the rest, `except:` or
`except e:`, has one type for all the errors that reach it. Begin with the type of the
first one in the text and take each next one in turn. The same type changes
nothing. If exactly one of the two converts to the other, take the one that is
converted to. If both do or neither does, take `Error` when both can be written.
When one of them cannot, there is no common type (`noCommonError`), and neither
is there when one of the errors does not convert to the type found at the end. The
`try` is then rejected even if its handler does not name the error. So with

```
try:
    f()  # raises EA
    g()  # raises EB
except as e:
    print(e)
```

`e` is an `Error` when `EA` and `EB` do not convert to each other, and has
none of their fields.
:::

:::readable MojoGrimoire.Parse.conversionDecl? MojoGrimoire.Parse.leavingConversions MojoGrimoire.Parse.withConversions
*Rule: errors that leave a function.* An error that a function passes on to its
caller, in a function that raises another type, is converted where it leaves.
The values of the function's variables die before the conversion. The program
has a hidden function for each conversion that is needed.
:::

```pins
MojoGrimoire.Parse.errorsOf 5019464466915715030

MojoGrimoire.Parse.callErrors 4400858261910082889

MojoGrimoire.Parse.methodErrors 6346648241858349915

MojoGrimoire.Parse.exprErrors 17728539158927138760

MojoGrimoire.Parse.listErrors 16339261856647456529

MojoGrimoire.Parse.placeErrors 16061677860336617204

MojoGrimoire.Parse.stmtErrors 11865470015264723885

MojoGrimoire.Parse.blockErrors 11544398228368619829

MojoGrimoire.Parse.distinctTypes 15480725513612913356

MojoGrimoire.Parse.convertedError? 13486407773800747127

MojoGrimoire.Parse.errorFits 6557025014715432124

MojoGrimoire.Parse.commonError 5962084345224402578

MojoGrimoire.Parse.restError 369004672767199685

MojoGrimoire.Parse.conversionDecl? 1832662293419711434

MojoGrimoire.Parse.leavingConversions 15641396436114671238

MojoGrimoire.Parse.withConversions 9630032189024629221

MojoGrimoire.Parse.takesErrorType 6664829043693885466
```
