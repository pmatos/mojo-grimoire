import VersoManual
import MojoGrimoire.Parse.FunctionDefaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default values of the library's parameters" =>

:::moduleDocs
:::

A call of a library function may leave out a parameter with a default value.

:::readable MojoGrimoire.Parse.settled
*Table: the default values.* `hex`, `bin` and `oct` write `0x`, `0b` and `0o`
before the digits; `prefix` replaces it, and is a string literal or a `StaticString`.
`isclose` and `assert_almost_equal` have `rtol` $`10^{-5}`, `atol` $`10^{-8}`
and `equal_nan` `False`, and an assert has an empty message. `perm(n)` counts
the orders of all $`n` things. `sort` need not keep the order of equal elements.
`count()` starts at 0 and has the step 1.
`prefetch(p)` has the options for reading. The count of a turn of bits has no default value: a call without it is an error.
`exit()` has the code 0. `getenv(name)` gives the empty text when there is no
such variable, and `setenv(name, value)` replaces one that is there.
:::

```pins
MojoGrimoire.Parse.settled 16619215485416518369
```
