import VersoManual
import MojoGrimoire.Check.ElaborationTypeFields
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Field reads after releases" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.Fields MojoGrimoire.Check.TypeCleanup.field_path MojoGrimoire.Check.TypeCleanup.field_elab
A named variable and each successive named field form a field path. Reading this path preserves its spelling and introduces no subscript computations.
:::

:::readable MojoGrimoire.Check.TypeCleanup.field_indices MojoGrimoire.Check.TypeCleanup.field_read MojoGrimoire.Check.TypeCleanup.after_releases
After any sequence of strict destructions of destructible storage in a quiet state outside instantiation, a field path that had an accepted source read still gives its original type. This includes implicit copies and reads through local references. The declared bindings must agree on their types and access, and implicit-copy checking must have the same setting.
:::

:::readable MojoGrimoire.Check.TypeCleanup.type_fields MojoGrimoire.Check.TypeCleanup.probe_fields MojoGrimoire.Check.TypeCleanup.probe_state MojoGrimoire.Check.TypeCleanup.copy_read
Typing a field path succeeds wherever its type is known. The probe that rejects an explicit copy of `None` or of a function value restores its starting state, and on a field path it rejects exactly when the path has type `NoneType` or a function type. An explicit copy of a field path accepted in one scope is therefore accepted with the same type in any quiet extended scope, and changes nothing there.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Fields 8004545896370810146

MojoGrimoire.Check.TypeCleanup.field_path 14425761405833585417

MojoGrimoire.Check.TypeCleanup.field_elab 16527503676845685580

MojoGrimoire.Check.TypeCleanup.field_indices 3415647730054652093

MojoGrimoire.Check.TypeCleanup.field_read 17582553627371707017

MojoGrimoire.Check.TypeCleanup.after_releases 13054539188726217228

MojoGrimoire.Check.TypeCleanup.type_fields 8854865816707963744

MojoGrimoire.Check.TypeCleanup.probe_fields 5490902246703479862

MojoGrimoire.Check.TypeCleanup.probe_state 14438475339450588124

MojoGrimoire.Check.TypeCleanup.copy_read 12366851581066109696
```
