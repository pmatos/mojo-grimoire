import VersoManual
import MojoGrimoire.Check.KeepNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements and scopes keep a variable" =>

:::moduleDocs (fingerprint := "15577635426720459408")
:::

A statement settles a variable `x` if it keeps the record of `x` and only
adds variables before the others, none named `x`. A scope keeps the record
of `x` and the names of all the variables if its block settles `x`, since
the scope removes the variables it adds. A conditional and a loop settle
`x` if their scopes keep it.

:::readable MojoGrimoire.Check.Untouched.Settles MojoGrimoire.Check.Untouched.ScopeKeeps MojoGrimoire.Check.Untouched.ScopeKeeps.keeps MojoGrimoire.Check.Untouched.Steady.settles MojoGrimoire.Check.Untouched.settles_cons (fingerprint := "8089027010337623487")
A step settles `x` when it keeps the record of `x` and adds only
variables not named `x` before the others; a scope keeps `x` when it
keeps its record and the names of all the variables. A step that keeps
`x` steady settles it, and a block of statements that each settle `x`
settles it.
:::

:::readable MojoGrimoire.Check.Untouched.drop_new MojoGrimoire.Check.Untouched.endScope_vars MojoGrimoire.Check.Untouched.checkScope_keeps (fingerprint := "5486272391157468677")
Dropping the records of the new names keeps the others and the record of
a name that is not new. The end of a scope keeps the variables it had at
its start. So a scope whose block settles `x` keeps it.
:::

:::readable MojoGrimoire.Check.Untouched.zipWith_names MojoGrimoire.Check.Untouched.joinStates_names MojoGrimoire.Check.Untouched.checkCond_vars MojoGrimoire.Check.Untouched.checkIf_settles MojoGrimoire.Check.Untouched.checkWhile_settles (fingerprint := "2990525324567571766")
Merging lists of records aligned by name keeps the names, and so does a
join. The condition of a plain test keeps every record. An `if` and a
`while` loop of a plain test whose scopes keep `x` settle it.
:::
