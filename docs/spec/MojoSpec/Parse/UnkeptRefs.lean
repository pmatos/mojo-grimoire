import VersoManual
import MojoGrimoire.Parse.UnkeptRefs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.UnkeptRefs` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "References that nothing uses: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.liesInValue MojoGrimoire.Parse.TyEnv.keepsNoValue
*Rule: a reference into a value that no variable holds.* A call on a line of its own may give a reference to a part
of a value that only that line makes: a lane of a number, a field of what a call gives, or what a method of such a value
refers to. Nothing uses the reference, so the line is valid, and the value dies after it:

```
def up(ref x: Int) -> ref[x] Int: ...

up(n[0])            # as _ = up(n[0])
up(make().part)
make().first()
```
:::

```pins

MojoGrimoire.Parse.TyEnv.liesInValue 2583367197036375231

MojoGrimoire.Parse.TyEnv.keepsNoValue 18002527479211248577
```
