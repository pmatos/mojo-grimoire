import VersoManual
import MojoGrimoire.Check.ElaborationTypeFields
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads after releases" =>

:::moduleDocs (fingerprint := "4733334136839749587")
:::

:::readable MojoGrimoire.Check.TypeCleanup.Fields MojoGrimoire.Check.TypeCleanup.field_path MojoGrimoire.Check.TypeCleanup.field_elab (fingerprint := "1351300552066850615")
A named variable and each successive named field form a field path. Reading this path preserves its spelling and introduces no subscript computations.
:::

:::readable MojoGrimoire.Check.TypeCleanup.field_indices MojoGrimoire.Check.TypeCleanup.field_read MojoGrimoire.Check.TypeCleanup.after_releases (fingerprint := "9615087377690451227")
After any sequence of strict destructions of destructible storage in a quiet state outside instantiation, a field path that had an accepted source read still gives its original type. This includes implicit copies and reads through local references. The declared bindings must agree on their types and access, and implicit-copy checking must have the same setting.
:::

:::readable MojoGrimoire.Check.TypeCleanup.type_fields MojoGrimoire.Check.TypeCleanup.probe_fields MojoGrimoire.Check.TypeCleanup.probe_state MojoGrimoire.Check.TypeCleanup.copy_read (fingerprint := "16261674314002144155")
Typing a field path succeeds wherever its type is known. The probe that rejects an explicit copy of `None` restores its starting state, and on a field path it rejects exactly when the path has type `NoneType`. An explicit copy of a field path accepted in one scope is therefore accepted with the same type in any quiet extended scope, and changes nothing there.
:::
