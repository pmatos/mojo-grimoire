import VersoManual
import MojoGrimoire.Comptime.ToldByDefaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What default values tell of parameters: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.inferDefaults MojoGrimoire.Comptime.toldByDefault MojoGrimoire.Comptime.toldInOrder MojoGrimoire.Comptime.typeWithUnknown? MojoGrimoire.Comptime.namesUnknown MojoGrimoire.Comptime.appliedBy? MojoGrimoire.Comptime.isToldType MojoGrimoire.Comptime.namesParameter
*Rule: inference from default values.* A parameter in brackets that neither the
brackets nor the arguments of the call fix takes what the type of a default
value that the call uses tells: with `def f[X: Copyable](a: X = 5)`, the call
`f()` has `X` equal to `Int`, and `f("a")` has `String`. The value may name a parameter that
has no value yet: with `def f[X: Copyable, n: Int = 3](a: X = n + 1)`, the call `f()` has `X`
equal to `Int`, whatever `n` is. If its type names one, the value is `typeMismatch` for an `X`, as
`T()` is where nothing before `a` tells `T`, neither the brackets nor an argument. It
tells nothing for a parameter of that same type, `a: T = T()`. A word
in a text, a member after a `.` and the name of an argument name no parameter. For `a: IntLiteral = 5` it is
the literal itself.
:::

:::readable MojoGrimoire.Comptime.inferCall
*Rule: default values that tell.* An argument that a call leaves out tells of the parameters in brackets by its
default value: `def f[X: Writable](a: X = 5)` runs with `X` as `Int` for `f()`. Arguments and
default values tell in the order of the parameters.
:::

```pins
MojoGrimoire.Comptime.namesParameter 10985869411159153200

MojoGrimoire.Comptime.toldByDefault 14203625878451470572

MojoGrimoire.Comptime.inferDefaults 15911828992667388706

MojoGrimoire.Comptime.inferCall 3364087435751269871
```
