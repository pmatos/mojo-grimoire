import VersoManual
import MojoGrimoire.Parse.PatternLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Patterns that need compile-time code" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.beforeMember MojoGrimoire.Parse.typeSubjectLine MojoGrimoire.Parse.expectedMemberLine MojoGrimoire.Parse.namedBracesLine
*Definition: code of compile time without a word for it.* A `match` whose subject
is a type, and a member `.c` that is no case of an `enum`, no member of `DType`
and not called, or called with a named argument or as a method of any type (`.copy(x)`, `.__init__(3)`), are decided when the program is built. So a program with one of
them has compile-time code. The value of a call `T.m()` is no type, and the
members in a decorator have their own meaning. In `x ^ .c` the `^` is a transfer,
so `c` is a member of `x`. Braces with a name before a value, `{x=1}`, need the type that is
expected of them in the same way.
:::

:::readable MojoGrimoire.Parse.holdNoKeys MojoGrimoire.Parse.bareBracesLine
Braces that hold no keys may be a value of a struct of the program, so the types of a program that has both are found
together with its compile-time code.
:::

```pins
MojoGrimoire.Parse.beforeMember 9484176274378363534

MojoGrimoire.Parse.typeSubjectLine 14600364734090429669

MojoGrimoire.Parse.expectedMemberLine 13753649740005303670

MojoGrimoire.Parse.namedBracesLine 18153033751090331238

MojoGrimoire.Parse.holdNoKeys 18350954480665330966

MojoGrimoire.Parse.bareBracesLine 8648133134597374237
```
