import VersoManual
import MojoGrimoire.Check.Exponent
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Exponent` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The exponent of an in-place power: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.exponentCall MojoGrimoire.Check.exponentSig
*Rule: the exponent of `**=`.* `x **= y` on a number or a vector takes an `Int`
and nothing else, where `x ** y` takes a number of any kind. So `x **= 1.5` is an
error even when $`x` is a `Float64`, and so is a `UInt8`:

```
def main():
    var x = 2.5
    x = x ** 1.5
    x **= 2
    x **= x
```

The last line is `typeMismatch`.
:::

```pins
MojoGrimoire.Check.exponentCall 17931438088524717659

MojoGrimoire.Check.exponentSig 11156901055421382883
```
