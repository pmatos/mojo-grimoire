import VersoManual
import MojoGrimoire.Check.InitializerReturn
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Returning a replacement receiver" =>

:::moduleDocs
:::

An initializer can supply a replacement for `self` with `return e`. On a reachable path the old receiver must be allowed to end as a whole before the new value takes its place.

:::readable MojoGrimoire.Check.checkExprAs_copyVar MojoGrimoire.Check.copyVar_mode
On a reachable path an explicit copy of an ordinary variable requires the variable to be initialized. It uses the same value rule with or without the receiver as assignment target.
:::

:::readable MojoGrimoire.Check.checkStmt_initializerReturn
Suppose the first parameter is `out self`, the result type is `None` and there is no reference origin. A separate result parameter would rule out a value return. The receiver is under construction and every local reference has only whole variables as origins.

Suppose that `e` uses ordinary value mode and needs neither a contextual list type nor a list length diagnostic. Validating it against `self` preserves the state apart from recorded changes and establishes a property at the receiver type.

An accepted return establishes that property and passes the end test for the previous receiver at its root. Control cannot fall through to the next statement.
:::

```pins
MojoGrimoire.Check.checkExprAs_copyVar 5932013747556222743

MojoGrimoire.Check.copyVar_mode 16502251070792552639

MojoGrimoire.Check.checkStmt_initializerReturn 11922702670333300491
```
