import VersoManual
import MojoGrimoire.Parse.DictValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Dictionary literals" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.dictTypes? MojoGrimoire.Parse.TyEnv.fitAll MojoGrimoire.Parse.dictLiteral
*Rule: the type of a dictionary literal.* Where a type of dictionaries is
expected, each key and each value takes its type from it. Where none is
expected, the first pair alone gives the types, each as a variable declared
with that value has. A key or a value that does not fit, a type that
cannot be that of a key, and one that cannot be copied leave the literal
without a type, which is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.emptyBraces MojoGrimoire.Parse.bracesValue
*Rule: empty braces.* `{}` where a type is expected is a call of that type
without arguments: an empty dictionary, a zero, or a value of a struct of the program.
Where none is expected it has no type, as `[]` has none.
:::

```pins

MojoGrimoire.Parse.dictTypes? 11546841181503320135

MojoGrimoire.Parse.TyEnv.fitAll 17033312777937266088

MojoGrimoire.Parse.dictLiteral 7674172079146455008

MojoGrimoire.Parse.emptyBraces 6775703623710895579

MojoGrimoire.Parse.bracesValue 14122828657068958689
```
