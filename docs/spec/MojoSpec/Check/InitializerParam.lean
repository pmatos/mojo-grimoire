import VersoManual
import MojoGrimoire.Check.InitializerParam
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Assignment to a mutable parameter" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.paramState_mutable MojoGrimoire.Check.checkSimple_mutableParam
A mutable parameter starts with permission to change its value. Suppose a visible `mut` parameter has its entry record and every locally bound reference has only whole variables as origins. The expression on the right uses ordinary value mode. It needs neither a contextual type for a list literal nor a length diagnostic for a list literal where `Int` is expected.

The same rule for ending the previous value applies here as for a replacement of the receiver. If validating the value against the parameter’s type can affect only the recorded changes, an accepted assignment keeps the property established by that validation. It replaces the parameter's record with its entry record and leaves all other bindings alone.
:::

```pins
MojoGrimoire.Check.checkSimple_mutableParam 6659362493071195963

MojoGrimoire.Check.paramState_mutable 14217734348495777510
```
