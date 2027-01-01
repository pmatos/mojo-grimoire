import VersoManual
import MojoGrimoire.Core.StaticMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Core.StaticMethods` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Static methods of a struct: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.StructDecl.nextName MojoGrimoire.Core.StructDecl.staticAt MojoGrimoire.Core.StructDecl.withStatics MojoGrimoire.Core.staticNames
*Definition: methods of one name.* A static method and one with a receiver may
share a name. The struct keeps which of the declarations are static by the name
that tells the later ones from the first.
:::

```pins
MojoGrimoire.Core.StructDecl.nextName 7934375480841420943

MojoGrimoire.Core.StructDecl.staticAt 14153308379886148203

MojoGrimoire.Core.StructDecl.withStatics 7906501884705103543

MojoGrimoire.Core.staticNames 6350668777741102243

```
