import VersoManual
import MojoGrimoire.Parse.SmallCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that stand for an expression: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.smallCalls MojoGrimoire.Parse.bracketGroup MojoGrimoire.Parse.commaParts MojoGrimoire.Parse.namedPart
*Definition: a call that stands for an expression.* Some functions of the library
take all of their arguments in brackets. A call of one of the functions below
stands for an expression that is known without the rest of the program, if the
file imports the function and gives its name to nothing else.
:::

:::readable MojoGrimoire.Parse.withoutEmptyBrackets MojoGrimoire.Parse.openFunctions
*Rule: empty brackets.* `max[](1, 2)` is `max(1, 2)`, and so for the other functions of the
prelude above and for every method: `s.upper[]()` is `s.upper()`. After a field empty brackets
are a subscript.
:::

:::readable MojoGrimoire.Parse.abortTexts
*Rule: a message with holes.* `abort(t"…")` takes the text of the t-string, though
another function with a parameter of the type `String` takes no t-string.
:::

:::readable MojoGrimoire.Parse.platformValue MojoGrimoire.Parse.platformParts
*Rule: `platform_map`.* `platform_map["name", linux=a, macos=b]()` of
`std.sys.info` is $`a`, since programs run on Linux. The two values have to be of
one type. Without a value for Linux the call is a `violatedConstraint` where the
program reaches it. Without either it is a call of a function that gives nothing.
Another keyword is `unexpectedKeyword`, and a second value without a name `arityMismatch`.
:::

:::readable MojoGrimoire.Parse.functionNameValue MojoGrimoire.Parse.handleQuestion
*Rule: `get_function_name`.* `get_function_name[f]()` of `std.reflection` is the
name of the function $`f` as it is declared. Where $`f` is not a function declared
once, this and `get_linkage_name[f]()` are questions of `reflect_fn[f]`.
:::

```pins
MojoGrimoire.Parse.withoutEmptyBrackets 4212925213318114569

MojoGrimoire.Parse.openFunctions 12754311032426545181

MojoGrimoire.Parse.smallCalls 9048856410484495413

MojoGrimoire.Parse.bracketGroup 5837356862632227375

MojoGrimoire.Parse.commaParts 10793993123061238629

MojoGrimoire.Parse.namedPart 597366318737487674

MojoGrimoire.Parse.platformValue 7463937885525051866

MojoGrimoire.Parse.functionNameValue 7651416807765652785

MojoGrimoire.Parse.abortTexts 1423690932666063197

MojoGrimoire.Parse.platformParts 14649617757779623902

MojoGrimoire.Parse.handleQuestion 16859873582187215906
```
