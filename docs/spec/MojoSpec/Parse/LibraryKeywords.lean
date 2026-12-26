import VersoManual
import MojoGrimoire.Parse.LibraryKeywords
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.LibraryKeywords` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Keywords in calls of the standard library: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.leading MojoGrimoire.Parse.bindParameters
*Rule: functions and methods.* The arguments bind to the parameters of the one
overload that takes them. When the function has one form and they do not bind to
it, the reason is the error; when it has several, no form matches. The names are
covered where no parameter is left out before one that is given, but for one
that is 0 then: `xs.index(3, stop=2)` starts at 0. The name `unsafe_uninit_length` alone chooses the
form of `resize` that adds elements without a value.
:::

:::readable MojoGrimoire.Parse.unboundValues
*Rule: a method that nothing declares.* The names of its arguments bind to nothing. `fromkeys` of
a dictionary takes `keys` and `value`, by position or by name.
:::

:::readable MojoGrimoire.Parse.bindLibrary MojoGrimoire.Parse.placedCallee
*Definition: a call with a place.* The place of an assert (`placeAsserts`) fills no
parameter, and goes with the name of the function. The other arguments bind as if it were not there.
:::

:::readable MojoGrimoire.Parse.Filler
*Definition: what a call passes for a parameter.* It is an argument, by its place in
the text, or the number that the library gives a parameter that is left out.
:::

:::readable MojoGrimoire.Parse.inTextOrder
*Rule: the order of evaluation.* The arguments run in the order of the text, and
fill the parameters after that: `s.replace(new=f(), old=g())` calls `f` first.
:::

:::readable MojoGrimoire.Parse.fillers
*Rule: parameters that only a keyword reaches.* A function that has some may be
given any of them, and may lack a parameter with a default value before them:
`assert_almost_equal(a, b, atol=0.1)` has no message. The same holds for
`count` of `std.itertools`, both of whose parameters have a default value:
`count(step=2)` starts at 0. A call of a
function on blocks of memory gives every parameter, so it leaves none out.
:::

:::readable MojoGrimoire.Parse.bindText MojoGrimoire.Parse.staticBytes
*Rule: `print` and `String`.* Both take any number of values, `sep` and `end`, and
`print` takes `flush`, a `Bool`. The values and the keywords
run in the order of the text. A `sep`, `end` or `flush` of another type is
`typeMismatch`, after the errors of the values. Any other keyword is unexpected for `print`, and
no form of `String` matches it, but for `unsafe_from_utf8`, `from_utf8` and
`from_utf8_lossy`, each of which alone gives the bytes of the new text, and
`unsafe_from_utf8_ptr`, which gives a pointer to them, with a zero byte after the
last. `StringSpan` and `StaticString` take the first two, and no form of `StaticString` has any other.
:::

:::readable MojoGrimoire.Parse.bindSplit
*Rule: `split`.* It takes a separator `sep` and a limit `maxsplit`, each by its name or in this
order. `None` as the separator is none, so the text is cut at whitespace.
:::

:::readable MojoGrimoire.Parse.withoutStop
*Rule: a search to the end.* `None` as the position where a search in a list stops
is the end of the list, as if it were not given.
:::

:::readable MojoGrimoire.Parse.lacksArguments
*Rule: methods of numbers without their arguments.* A call `x.m()` of a method that needs an argument
is `arityMismatch`. A literal has no method `__hash__`, so `(3).__hash__()` is `unknownAttribute`.
:::

```pins
MojoGrimoire.Parse.lacksArguments 14372640814551313464

MojoGrimoire.Parse.leading 10698552636184227038

MojoGrimoire.Parse.bindLibrary 13558855881298842807

MojoGrimoire.Parse.bindText 9649534655082938785

MojoGrimoire.Parse.fillers 17083518599711019756

MojoGrimoire.Parse.bindSplit 15850434848161964860

MojoGrimoire.Parse.Filler 13406266473767704703

MojoGrimoire.Parse.inTextOrder 14094360062463005344

MojoGrimoire.Parse.staticBytes 7298404620516485471

MojoGrimoire.Parse.unboundValues 8124515464392365243
MojoGrimoire.Parse.bindParameters 6029594654167390652

MojoGrimoire.Parse.placedCallee 12768778780526038529

MojoGrimoire.Parse.withoutStop 5907309224225002979

```
