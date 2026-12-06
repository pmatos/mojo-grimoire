import VersoManual
import MojoGrimoire.Check.ElaborationDropFits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "How a misfit is reported" =>

:::moduleDocs (fingerprint := "16291690376717198151")
:::

A call and the initialization of a list or an array accept every argument alike, and leave the same state: they differ only in the error of a misfit, but for a literal of a list or an array: an initialization checks it as a literal of its own type, and a call converts it to its parameter's type. Both check its elements the same way, so the two agree on every argument, by induction on its size.

:::readable MojoGrimoire.Check.TypeCleanup.SameSuccess.symm MojoGrimoire.Check.TypeCleanup.SameSuccess.err MojoGrimoire.Check.TypeCleanup.SameSuccess.trans MojoGrimoire.Check.TypeCleanup.typedFirst_same (fingerprint := "12916757823464273743")
Checks that agree on what they accept and the state they leave agree the other way round, and in a chain, and a check that agrees with one that fails fails. A check with its typing first on a failure agrees with the check.
:::

:::readable MojoGrimoire.Check.TypeCleanup.expectArg_fits MojoGrimoire.Check.TypeCleanup.passValue_fits MojoGrimoire.Check.TypeCleanup.literalElem_fits MojoGrimoire.Check.TypeCleanup.requireMutable_fits MojoGrimoire.Check.TypeCleanup.passPlace_fits MojoGrimoire.Check.TypeCleanup.resultCopyLast_same MojoGrimoire.Check.TypeCleanup.resultCopyLast_fits MojoGrimoire.Check.TypeCleanup.passExprArg_fits (fingerprint := "18361870219413962675")
Fitting an argument's type, passing a value, the element type of a literal, requiring a place to be mutable, passing a place, and checking a value and then its type are accepted alike whatever the misfit they report; checking a value and then its type agrees with checking the value and fitting the type it gives. So is passing a value argument, by a call and by an initialization, neither of which is an overload's.
:::

:::readable MojoGrimoire.Check.TypeCleanup.ite_bind' MojoGrimoire.Check.TypeCleanup.listTy MojoGrimoire.Check.TypeCleanup.litTy MojoGrimoire.Check.TypeCleanup.checkArg_list (fingerprint := "3888967759064478355")
*Definition: the type of a list literal argument.* A list literal argument is passed as a value, given a type, and fitted to its parameter. A literal of `Int`s of any length but 1 is given its parameter's type once its elements are checked. A literal with no type that holds an empty literal is a misfit where no list or array fits. A literal with no typed list or array type, or one that a call initializing a list or an array is given, has the type of the literal as a value. Any other is converted to its type, its elements checked as the arguments of a call.
:::

:::readable MojoGrimoire.Check.TypeCleanup.mutableTransfer MojoGrimoire.Check.TypeCleanup.argCheck MojoGrimoire.Check.TypeCleanup.checkArg_value MojoGrimoire.Check.TypeCleanup.checkArg_place (fingerprint := "15924812409046851642")
*Definition: the value arm.* An argument that is neither a place nor a list literal is checked as a value, by reference or not, and a transfer `q^` passed `mut` needs `q` to have an origin of its own and to be mutable. A place argument has its indices checked, again with every check on where it goes through the element of an `Int` passed `mut` or `ref`, and is passed as a place.
:::

:::readable MojoGrimoire.Check.TypeCleanup.list_args MojoGrimoire.Check.TypeCleanup.typedArm_same MojoGrimoire.Check.TypeCleanup.litTy_fits MojoGrimoire.Check.TypeCleanup.checkArg_fits MojoGrimoire.Check.TypeCleanup.checkArgs_fits (fingerprint := "3659858948615651018")
A list literal that is not of `Int`s is checked as a value whatever its context. A literal of a list or an array converted by a call agrees with the literal as a value once their arguments agree. So the type of a list literal argument, an argument, and the arguments of a call agree between a call and an initialization, each by the agreement of the smaller arguments inside it.
:::
