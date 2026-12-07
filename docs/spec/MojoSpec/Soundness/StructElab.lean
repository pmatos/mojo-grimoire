import VersoManual
import MojoGrimoire.Soundness.StructElab
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads and constructions keep their form" =>

:::moduleDocs (fingerprint := "2653330773720361869")
:::

In a function that owns no slot to destroy, the expressions with struct parameters keep their form. A field read is a place of fields, with no index, so it has no temporary to name and nothing to destroy inside it. A construction, like a call of a function, returns a value, never a reference, and no subscript in it is read late.

:::readable MojoGrimoire.Soundness.tempPlace_fields MojoGrimoire.Soundness.elabPlace_fields (fingerprint := "6934306641167976994")
A place of fields keeps its form, and nothing is destroyed at it.
:::

:::readable MojoGrimoire.Soundness.NoOrigins (fingerprint := "4270707247190482866")
*Definition: calls that return values.* Every call of a function or construction admitted here returns a value, not a reference.
:::

:::readable MojoGrimoire.Soundness.lateGetter_constructs MojoGrimoire.Soundness.lateGetter_field MojoGrimoire.Soundness.fieldArg_call MojoGrimoire.Soundness.fieldArg_not_late MojoGrimoire.Soundness.fieldArg_place (fingerprint := "12208791684886987348")
No construction and no call of a function admitted here is a subscript read late. An argument that is a call calls a function or constructs a struct, and one that is a place is a variable or a field read.
:::

:::readable MojoGrimoire.Soundness.tempExpr_field MojoGrimoire.Soundness.tempArgs_field (fingerprint := "17134217621410861550")
When every call returns a value, naming temporaries keeps every argument, and every list of arguments.
:::

:::readable MojoGrimoire.Soundness.elabExpr_field MojoGrimoire.Soundness.elabOps_field (fingerprint := "16770922638812266623")
With no owned slot to destroy, every argument, and every list of arguments, keeps its form.
:::
