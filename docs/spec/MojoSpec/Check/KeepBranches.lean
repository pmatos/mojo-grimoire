import VersoManual
import MojoGrimoire.Check.KeepBranches
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conditionals and loops keep a variable" =>

:::moduleDocs
:::

A conditional or a loop keeps the record of a variable that its condition
and its blocks keep. Joining two states that agree on the variable keeps
it, since joining a record with itself changes nothing. The sections that follow
carry these facts to every statement of plain operands.

:::readable MojoGrimoire.Check.Untouched.joinUninit_of_subset MojoGrimoire.Check.Untouched.joinMay_self MojoGrimoire.Check.Untouched.find_zip_same
Adding uninitialized parts that a list already covers changes nothing,
and so joining a record with itself gives the record. Merging two lists
of records aligned by name, with a merge that keeps the first name and
gives back a record merged with itself, keeps the first record of a name
on which the two lists agree.
:::

:::readable MojoGrimoire.Check.Untouched.joinStates_keeps_visible MojoGrimoire.Check.Untouched.checkIf_keeps_visible
Joining two states aligned by name that agree on the record of a variable
keeps that record. So an `if` keeps the record of a variable when its
condition and both of its blocks do, and the blocks, run from states with
the same variables, end with variables of the same names.
:::

:::readable MojoGrimoire.Check.Untouched.visible_joinMay MojoGrimoire.Check.Untouched.checkLoop_readonly MojoGrimoire.Check.Untouched.checkWhile_keeps_visible
Joining a state's records with records aligned by name keeps a record on
which both agree. The check of what a loop's body leaves reads the state
and changes nothing. So a `while` loop whose body holds no
$`\mathsf{break}` or $`\mathsf{continue}` of its own keeps the record of
a variable when its condition and body do and keep the names of all the
variables, through the second pass over its condition and body too.
:::

```pins
MojoGrimoire.Check.Untouched.joinUninit_of_subset 15236732751228454399

MojoGrimoire.Check.Untouched.joinMay_self 17082207497510254563

MojoGrimoire.Check.Untouched.find_zip_same 17863616736390973813

MojoGrimoire.Check.Untouched.joinStates_keeps_visible 7370759074339453906

MojoGrimoire.Check.Untouched.checkIf_keeps_visible 15381900205006839937

MojoGrimoire.Check.Untouched.visible_joinMay 15166629592109397857

MojoGrimoire.Check.Untouched.checkLoop_readonly 9125450428592323164

MojoGrimoire.Check.Untouched.checkWhile_keeps_visible 468517887843715644
```
