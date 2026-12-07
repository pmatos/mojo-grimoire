import VersoManual
import MojoGrimoire.Check.ElaborationTypeRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reference and value reads" =>

:::moduleDocs (fingerprint := "443061509573009720")
:::

:::readable MojoGrimoire.Check.TypeCleanup.throw_readonly MojoGrimoire.Check.TypeCleanup.init_readonly MojoGrimoire.Check.TypeCleanup.quiet_init MojoGrimoire.Check.TypeCleanup.originsStep MojoGrimoire.Check.TypeCleanup.origin_presence MojoGrimoire.Check.TypeCleanup.quiet_origins MojoGrimoire.Check.TypeCleanup.bind_value MojoGrimoire.Check.TypeCleanup.choose_read (fingerprint := "15615252657408213285")
A read through a local reference requires its named origin bindings to exist. A read accepted in one scope is accepted with the same type in any quiet extended scope, whatever its initialization history, and changes nothing there.
:::

:::readable MojoGrimoire.Check.TypeCleanup.read_readonly MojoGrimoire.Check.TypeCleanup.locate_readonly MojoGrimoire.Check.TypeCleanup.copy_policy MojoGrimoire.Check.TypeCleanup.use_place (fingerprint := "6472370783448085294")
A successful read changes no state, and locating a place as a reference target changes no state either. An implicit copy accepted in one scope is accepted in another with the same copy policy. A read by reference or by value accepted in one scope is therefore accepted with the same type in any quiet extended scope with the same copy policy. The location can be a root, a field or an indexed place.
:::
