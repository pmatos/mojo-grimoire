import VersoManual
import MojoGrimoire.Soundness.ScalarArgCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the arguments of a call" =>

:::moduleDocs (fingerprint := "14269732701011176790")
:::

In a program of scalar functions, an argument for an `Int` or `Bool` parameter is passed by value, so no other argument can alias it. Validating it reads the state and changes nothing, and a valid argument has its parameter's type. A variable passed as an argument is read once every argument is evaluated, so it is validated again at that point; since validating the other arguments changes nothing, it has not changed.

:::readable MojoGrimoire.Soundness.ScalarCheck.expectSame MojoGrimoire.Soundness.ScalarCheck.markReads (fingerprint := "13506614370794864228")
Comparing the type of an argument with its parameter's reads the state, and succeeds only when the two types are the same. Taking the position of a read in the history of changes reads the state and gives the number of changes recorded so far.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableRead MojoGrimoire.Soundness.ScalarCheck.scalarCheckVariableCopy MojoGrimoire.Soundness.ScalarCheck.variableUse (fingerprint := "526459341972735600")
Using a variable by reference reads its place, and using it by value copies its place. In a frame of `Int` and `Bool` variables, each owned or read-only, either use reads the state and has the variable's type; where ownership is validated, the variable is initialized.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.locOfAs_call MojoGrimoire.Soundness.ScalarCheck.lateLocs_call (fingerprint := "15471649846848995134")
In a program of scalar functions, a call, whatever its arguments, points into no place. An operand evaluated after it therefore has nothing of it to change before the operation reads it.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarPlaces MojoGrimoire.Soundness.ScalarCheck.scalarLateLocs MojoGrimoire.Soundness.ScalarCheck.scalarLiteralLocs (fingerprint := "5115247944496168053")
In a program of scalar functions, the only place a scalar expression is read from late is the expression itself when it is a variable. A scalar expression has no list or array literal element to read late.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.unchangedAtMark MojoGrimoire.Soundness.ScalarCheck.recheckOne (fingerprint := "7479059063142820787")
A place checked at the position that is still the end of the history of changes is unchanged. When validating a scalar expression by reference reads the state, validating again, at that position, the place it is read from late reads the state too.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.resultCopyRetry (fingerprint := "7793642928899528796")
When an operand of the type `t` is validated as a value, and its first validation reads the state and gives it a type, the whole validation, which may retry after an implicit copy, reads the state and gives the operand the type `t`. The retry never succeeds.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarArgument MojoGrimoire.Soundness.ScalarCheck.scalarArguments (fingerprint := "14123016648117520509")
When validating a scalar argument for a scalar parameter reads the state, by reference or by value, validating it as the argument of that parameter reads the state, gives it the parameter's type, and gives the places it is read from late with the number of changes recorded so far. Validating the scalar arguments of a call against scalar parameters reads the state, finds exactly one argument for each parameter, gives each its parameter's type, and gives, for each, the places it is read from late.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs (fingerprint := "3771835957242759124")
No argument for a scalar parameter is a location that another argument could alias, since each is passed by value.
:::
