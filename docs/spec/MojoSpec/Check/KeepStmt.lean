import VersoManual
import MojoGrimoire.Check.KeepStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a step keeps of one variable" =>

:::moduleDocs
:::

A step keeps a variable steady when it keeps the variable's record and the
names of all the variables. A step that keeps every record keeps each
variable steady. Setting a record, marking a move and transferring a
place keep steady every variable but the one they change, and the checks
of what may end read the state.

:::readable MojoGrimoire.Check.Untouched.steadyView MojoGrimoire.Check.Untouched.Steady MojoGrimoire.Check.Untouched.SameVars.steady MojoGrimoire.Check.Untouched.Preserves.bindThrow MojoGrimoire.Check.Untouched.Preserves.map MojoGrimoire.Check.Untouched.lookup_name MojoGrimoire.Check.Untouched.Preserves.lookupBind
A step keeps `x` steady when it keeps the record of `x` and the names of
all the variables, and one that keeps every record keeps each variable
steady. A change in reachability alone cannot disturb this property.
A step followed by an error keeps any observation, and so does a step whose result is then changed by a function. Looking up a name finds a record of that name, so what follows a lookup may use it.
:::

:::readable MojoGrimoire.Check.Untouched.setVar_names MojoGrimoire.Check.Untouched.setVar_steady MojoGrimoire.Check.Untouched.markMoved_steady MojoGrimoire.Check.Untouched.requireTransferable_readonly MojoGrimoire.Check.Untouched.transferPlace_steady
Setting a record keeps the names of the variables, and keeps steady each
variable of another name. Marking a place moved and transferring it keep
steady each variable other than the one at the root of the place.
:::

:::readable MojoGrimoire.Check.Untouched.checkPartEnd_readonly MojoGrimoire.Check.Untouched.checkEnd_readonly MojoGrimoire.Check.Untouched.checkExit_readonly MojoGrimoire.Check.Untouched.checkConstructed_readonly MojoGrimoire.Check.Untouched.rejectTypeName_readonly MojoGrimoire.Check.Untouched.literalElem_readonly MojoGrimoire.Check.Untouched.misfitFirst_preserves
Checking that a part or a variable may end, the state at a return, a
construction, a type name, and an element of a literal read the state.
Reporting a misfit first keeps an observation that each of its checks
keeps.
:::

```pins
MojoGrimoire.Check.Untouched.steadyView 12327310586356855928

MojoGrimoire.Check.Untouched.Steady 4035135137471038324

MojoGrimoire.Check.Untouched.SameVars.steady 11464240462026646436

MojoGrimoire.Check.Untouched.Preserves.bindThrow 5229385107314887547

MojoGrimoire.Check.Untouched.Preserves.map 4349110615995426622

MojoGrimoire.Check.Untouched.lookup_name 16666904848460497304

MojoGrimoire.Check.Untouched.Preserves.lookupBind 17147674230508794608

MojoGrimoire.Check.Untouched.setVar_names 12193743759495037498

MojoGrimoire.Check.Untouched.setVar_steady 8100459552954056270

MojoGrimoire.Check.Untouched.markMoved_steady 8777259818453104135

MojoGrimoire.Check.Untouched.requireTransferable_readonly 7958746792074647367

MojoGrimoire.Check.Untouched.transferPlace_steady 9570197046319182570

MojoGrimoire.Check.Untouched.checkPartEnd_readonly 8743181944678210614

MojoGrimoire.Check.Untouched.checkEnd_readonly 10513632226761328942

MojoGrimoire.Check.Untouched.checkExit_readonly 15037671268000469802

MojoGrimoire.Check.Untouched.checkConstructed_readonly 11465822852647258337

MojoGrimoire.Check.Untouched.rejectTypeName_readonly 11298670598591593228

MojoGrimoire.Check.Untouched.literalElem_readonly 8095878660418996641

MojoGrimoire.Check.Untouched.misfitFirst_preserves 10430666177375524201
```
