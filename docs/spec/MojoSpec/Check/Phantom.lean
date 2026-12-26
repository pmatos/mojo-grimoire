import VersoManual
import MojoGrimoire.Check.Phantom
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Phantom`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Handlers that no error reaches: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.phantomState MojoGrimoire.Check.phantomOf
*Rule: joining in a handler that no error reaches.* In such a handler no variable
has a value where two ways meet, even one that both of them give it, and even if
one of them leaves the function. Only a `read` parameter in a register keeps its value:

```
except EB:  # never reached
    var y = T(1)
    if y.n > 0:
        use(y)
    use(y)  # uninitializedUse
```
:::

:::readable MojoGrimoire.Check.State.keptParams
*Definition: the parameters that a function must give back.* The caller goes on using a
`mut` parameter, so it must have a value where the function is left. In a handler that no
error reaches a `ref` parameter, and a `read` one that is not in a register, must have one too.
:::

```pins
MojoGrimoire.Check.phantomState 16742778606282374355

MojoGrimoire.Check.phantomOf 5441847053027487474

MojoGrimoire.Check.State.keptParams 11021715372451990271
```
