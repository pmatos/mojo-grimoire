import VersoManual
import MojoGrimoire.Check.ElaborationTypeRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reference and value reads" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.throw_readonly MojoGrimoire.Check.TypeCleanup.init_readonly MojoGrimoire.Check.TypeCleanup.quiet_init MojoGrimoire.Check.TypeCleanup.originsStep MojoGrimoire.Check.TypeCleanup.origin_presence MojoGrimoire.Check.TypeCleanup.quiet_origins MojoGrimoire.Check.TypeCleanup.bind_value MojoGrimoire.Check.TypeCleanup.choose_read
A read through a local reference requires its named origin bindings to exist. A read accepted in one scope is accepted with the same type in any quiet extended scope, whatever its initialization history, and changes nothing there.
:::

:::readable MojoGrimoire.Check.TypeCleanup.read_readonly MojoGrimoire.Check.TypeCleanup.locate_readonly MojoGrimoire.Check.TypeCleanup.copy_policy MojoGrimoire.Check.TypeCleanup.use_place
A successful read changes no state, and locating a place as a reference target changes no state either. An implicit copy accepted in one scope is accepted in another with the same copy policy. A read by reference or by value accepted in one scope is therefore accepted with the same type in any quiet extended scope with the same copy policy. The location can be a root, a field or an indexed place.
:::

```pins
MojoGrimoire.Check.TypeCleanup.throw_readonly 1175982526713240887

MojoGrimoire.Check.TypeCleanup.init_readonly 11110023128053386764

MojoGrimoire.Check.TypeCleanup.quiet_init 16334180568547063408

MojoGrimoire.Check.TypeCleanup.originsStep 4983246256650384006

MojoGrimoire.Check.TypeCleanup.origin_presence 10449115583186800331

MojoGrimoire.Check.TypeCleanup.quiet_origins 8018232587685139981

MojoGrimoire.Check.TypeCleanup.bind_value 2956602839582690817

MojoGrimoire.Check.TypeCleanup.choose_read 11957395545011498172

MojoGrimoire.Check.TypeCleanup.read_readonly 9798126030560470193

MojoGrimoire.Check.TypeCleanup.locate_readonly 17446315344293178512

MojoGrimoire.Check.TypeCleanup.copy_policy 16085293215640126482

MojoGrimoire.Check.TypeCleanup.use_place 10008703284230487894
```
