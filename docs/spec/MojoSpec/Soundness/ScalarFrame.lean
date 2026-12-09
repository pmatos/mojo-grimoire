import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs (fingerprint := "575917554967821082")
:::

Each scalar variable, an owned local, a parameter passed by value or a `mut` parameter, has its own root in the store. So does a struct parameter, whose cell is a temporary of the call. A frame relates those cells to the initialization facts for the variables in scope. It relates the variables to their bindings by name, not by position, since the parameters of a function are bound in the reverse of the order in which they are listed.

:::readable MojoGrimoire.Soundness.scalarBinding MojoGrimoire.Soundness.varBinding MojoGrimoire.Soundness.ScalarAccess.free MojoGrimoire.Soundness.varBinding_owned MojoGrimoire.Soundness.ScalarCell MojoGrimoire.Soundness.StructCell MojoGrimoire.Soundness.ScalarFrame (fingerprint := "9017003759483961780")
*Definition: a scalar frame.* A variable is bound at the root of its cell, and the binding is owned when the variable is: an owned variable has an owned binding, and a `read` or `mut` parameter one the function does not own. A cell belongs to a variable, owned, `read` or `mut`, of an `Int`, a `Bool` or a list of either, and holds a blank or a complete value of the variable's type; the cell of such a variable that the function does not own holds a scalar. Definite initialization and definite emptiness each restrict its contents. The cell of a struct parameter belongs to a `read` variable of a struct type and holds a whole value of the type. In a frame, the variables and the bindings name the same variables, in any order, and no name twice; each variable is bound at the root of a cell of its own, allocated in the store, whose contents agree with the variable, as a local's cell or as a struct parameter's. No struct of the program declares a destructor.
:::

:::readable MojoGrimoire.Soundness.ValueTy.local (fingerprint := "9320968494074189109")
A value type that is a local's type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.lookup_mem MojoGrimoire.Soundness.lookup_of_mem MojoGrimoire.Soundness.lookup_append_out MojoGrimoire.Soundness.apart_of_mem MojoGrimoire.Soundness.ScalarFrame.envDistinct MojoGrimoire.Soundness.ScalarFrame.same_of_loc MojoGrimoire.Soundness.ScalarFrame.lookupAny MojoGrimoire.Soundness.ScalarFrame.lookupLocal MojoGrimoire.Soundness.ScalarFrame.lookup MojoGrimoire.Soundness.ScalarFrame.lookupList (fingerprint := "7385611196121714125")
A name finds one of the bindings. When no two bindings share a name, each binding is the one its name finds, and a name that none of some new bindings has is found past them. Two bindings of different names, among bindings whose cells are pairwise apart, are in different cells. No two bindings of a frame share a name, two bindings of a frame in the same cell are the same, and each variable of a frame finds its own cell, whose contents agree with it: a local's cell when the variable has no struct type, so when it is a scalar. The cell of an initialized list variable holds a list of complete scalars at its root.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.overwrite MojoGrimoire.Soundness.ScalarFrame.overwrite MojoGrimoire.Soundness.ScalarFrame.push MojoGrimoire.Soundness.ScalarFrame.declare (fingerprint := "2570531878544663886")
A cell that held a scalar fits its variable when it comes to hold another scalar of the same type, and an overwrite keeps the cell of a struct parameter, so a frame is preserved by every overwrite of its store, such as a call leaves. Allocating at the end of the store preserves the existing cells, and binds a variable whose name the frame does not have to the newly allocated cell.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.exit (fingerprint := "16877799979113829343")
When a nested scope ends, dropping its leading variables and its new bindings preserves the frame of the outer scope, provided the remaining variables have the names of the outer variables, which name the outer bindings.
:::

:::readable MojoGrimoire.Soundness.ScalarRuns MojoGrimoire.Soundness.StructRuns MojoGrimoire.Soundness.TypedRuns (fingerprint := "14318792166935497320")
*Definition: an expression that runs.* An expression runs at a type when, at every fuel at which every function is safe to call with less fuel and from every store that agrees with the frame, its value, its operand and its result are of that type and overwrite the store for the variables of the frame. An expression of a struct type runs when, under the same conditions, its result and its operand are a whole value of the type and overwrite the store so. A typed expression runs when it does so at its type, a value type or a struct type.
:::
