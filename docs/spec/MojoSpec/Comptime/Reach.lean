import VersoManual
import MojoGrimoire.Comptime.Reach
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a run at compile time may reach: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.calledByLanguage MojoGrimoire.Comptime.namesFunction MojoGrimoire.Comptime.mayCall MojoGrimoire.Comptime.Slot.mayRun
*Definition: the code that a run may reach.* From the names in an expression, a
run may reach the functions and methods with these names, and then what their
bodies name. A struct that is named brings its initializers, its destructor, the
methods that the language calls and the structs of its fields. A function that is
named as a value may be called through that value.
:::

:::readable MojoGrimoire.Comptime.calledByOperator
*Definition: methods that no name calls.* An operator with two
operands, a subscript, an attribute or the call of a value calls these methods, and
finds the declaration that fits best where several have the name.
:::

```pins
MojoGrimoire.Comptime.calledByLanguage 12176496177254125736

MojoGrimoire.Comptime.namesFunction 10184343448069579539

MojoGrimoire.Comptime.mayCall 16911154879753654551

MojoGrimoire.Comptime.Slot.mayRun 3863575423728255131

MojoGrimoire.Comptime.calledByOperator 6697200125093216054
```
