import VersoManual
import MojoGrimoire.Check.KeepStmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What a step keeps of one variable" =>

:::moduleDocs (fingerprint := "17105200406956593945")
:::

A step keeps a variable steady when it keeps the variable's record and the
names of all the variables. A step that keeps every record keeps each
variable steady. Setting a record, marking a move and transferring a
place keep steady every variable but the one they change, and the checks
of what may end read the state.

:::readable MojoGrimoire.Check.Untouched.steadyView MojoGrimoire.Check.Untouched.Steady MojoGrimoire.Check.Untouched.SameVars.steady MojoGrimoire.Check.Untouched.Preserves.bindThrow MojoGrimoire.Check.Untouched.lookup_name MojoGrimoire.Check.Untouched.Preserves.lookupBind (fingerprint := "9309263641649670936")
A step keeps `x` steady when it keeps the record of `x` and the names of
all the variables, and one that keeps every record keeps each variable
steady. A step followed by an error keeps any observation. Looking up a
name finds a record of that name, so what follows a lookup may use it.
:::

:::readable MojoGrimoire.Check.Untouched.setVar_names MojoGrimoire.Check.Untouched.setVar_steady MojoGrimoire.Check.Untouched.markMoved_steady MojoGrimoire.Check.Untouched.requireTransferable_readonly MojoGrimoire.Check.Untouched.transferPlace_steady (fingerprint := "16016222478513016106")
Setting a record keeps the names of the variables, and keeps steady each
variable of another name. Marking a place moved and transferring it keep
steady each variable other than the one at the root of the place.
:::

:::readable MojoGrimoire.Check.Untouched.checkPartEnd_readonly MojoGrimoire.Check.Untouched.checkEnd_readonly MojoGrimoire.Check.Untouched.checkExit_readonly MojoGrimoire.Check.Untouched.checkConstructed_readonly MojoGrimoire.Check.Untouched.rejectTypeName_readonly MojoGrimoire.Check.Untouched.literalElem_readonly MojoGrimoire.Check.Untouched.misfitFirst_preserves (fingerprint := "4260731519683745683")
Checking that a part or a variable may end, the state at a return, a
construction, a type name, and an element of a literal read the state.
Reporting a misfit first keeps an observation that each of its checks
keeps.
:::
