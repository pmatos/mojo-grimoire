import VersoManual
import MojoGrimoire.Check.StmtCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements, case by case: readable blocks" =>

:::moduleDocs (fingerprint := "13853967508988377934")
:::

What checking a statement does, one kind of statement at a time. Each
result below states the steps that a statement of that kind takes, so that
a proof about statements rests on these statements, not on how the rules
of the previous section are written.

:::readable MojoGrimoire.Check.run_bind_ok MojoGrimoire.Check.typedFirst_throw (fingerprint := "10578463382343926168")
A sequence of two steps that succeeds runs its first step with success, and
runs the second from the state that the first left. A step that ends with
an error never succeeds, even when the error is a type error and the
expressions are typed first.
:::

:::readable MojoGrimoire.Check.checkSimple_decl_ok (fingerprint := "588166304475405590")
*Declarations.* A declaration that is accepted, of a type that hides no
name and may be declared, has a name that no variable in scope has. Its
initializer, if any, is checked at the declared type, and the declaration
then adds the variable to the scope: initialized when it has an
initializer, and uninitialized otherwise.
:::

:::readable MojoGrimoire.Check.checkSimple_assign_var (fingerprint := "17988497931038313187")
*Assignments to a variable.* When the value is not a list literal of
unknown element type, and not a literal that fits no `Int`, an assignment
to a variable takes the steps of an assignment to any place, without those
that only an element, a field or such a literal needs.
:::

:::readable MojoGrimoire.Check.checkSimple_print (fingerprint := "13941677891762649352")
*Printing.* A `print` is rejected when a variable in scope named `print`
hides it and its type has no `__call__`, once the arguments are typed.
Otherwise each argument is checked in order, after every argument is typed;
then the places and literals among them are checked again, and the loads
through getters are finished.
:::
