import VersoManual
import MojoGrimoire.Check.KeepBranches
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conditionals and loops keep a variable" =>

:::moduleDocs (fingerprint := "15604215794374889819")
:::

A conditional or a loop keeps the record of a variable that its condition
and its blocks keep. Joining two states that agree on the variable keeps
it, since joining a record with itself changes nothing. The sections that follow
carry these facts to every statement of plain operands.

:::readable MojoGrimoire.Check.Untouched.joinUninit_of_subset MojoGrimoire.Check.Untouched.joinMay_self MojoGrimoire.Check.Untouched.find_zip_same (fingerprint := "371504937936915265")
Adding uninitialized parts that a list already covers changes nothing,
and so joining a record with itself gives the record. Merging two lists
of records aligned by name, with a merge that keeps the first name and
gives back a record merged with itself, keeps the first record of a name
on which the two lists agree.
:::

:::readable MojoGrimoire.Check.Untouched.joinStates_keeps_visible MojoGrimoire.Check.Untouched.checkIf_keeps_visible (fingerprint := "18185016866744503816")
Joining two states aligned by name that agree on the record of a variable
keeps that record. So an `if` keeps the record of a variable when its
condition and both of its blocks do, and the blocks, run from states with
the same variables, end with variables of the same names.
:::

:::readable MojoGrimoire.Check.Untouched.visible_joinMay MojoGrimoire.Check.Untouched.checkLoop_readonly MojoGrimoire.Check.Untouched.checkWhile_keeps_visible (fingerprint := "14350499793305917550")
Joining a state's records with records aligned by name keeps a record on
which both agree. The check of what a loop's body leaves reads the state
and changes nothing. So a `while` loop keeps the record of a variable
when its condition and body do and keep the names of all the variables,
through the second pass over its condition and body too.
:::
