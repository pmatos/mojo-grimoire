import VersoManual
import MojoGrimoire.Parse.TruthTests
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values tested for truth" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isBoolable
*Definition: the types that can be tested for truth.* A number, a truth value, a text, a list and a
value of a type that is `Boolable` can be tested for truth.
:::

:::readable MojoGrimoire.Parse.mapperOf?
*Definition: what maps a value.* A function, and a value with a method `__call__`, such as a closure, of one parameter map a value to what the
call gives.
:::

```pins
MojoGrimoire.Parse.isBoolable 8200390515716101194

MojoGrimoire.Parse.mapperOf? 398475980807648697
```
