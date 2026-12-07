import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs (fingerprint := "4825920683568396908")
:::

Each scalar variable, an owned local, a parameter passed by value or a `mut` parameter, has its own root in the store. A frame relates those cells to the initialization facts for the variables in scope. It relates the variables to their bindings by name, not by position, since the parameters of a function are bound in the reverse of the order in which they are listed.

:::readable MojoGrimoire.Soundness.scalarBinding MojoGrimoire.Soundness.varBinding MojoGrimoire.Soundness.ScalarAccess.free MojoGrimoire.Soundness.varBinding_owned MojoGrimoire.Soundness.ScalarCell MojoGrimoire.Soundness.ScalarFrame (fingerprint := "8781621757935227959")
*Definition: a scalar frame.* A variable is bound at the root of its cell, and the binding is owned when the variable is: an owned variable has an owned binding, and a `read` or `mut` parameter one the function does not own. A cell belongs to a variable, owned, `read` or `mut`, of an `Int`, a `Bool` or a list of either, and holds a blank or a complete value of the variable's type; the cell of a variable the function does not own holds a scalar. Definite initialization and definite emptiness each restrict its contents. In a frame, the variables and the bindings name the same variables, in any order, and no name twice; each variable is bound at the root of a cell of its own, allocated in the store, whose contents agree with the variable.
:::

:::readable MojoGrimoire.Soundness.ValueTy.local (fingerprint := "9320968494074189109")
A value type that is a local's type is `Int` or `Bool`.
:::

:::readable MojoGrimoire.Soundness.lookup_mem MojoGrimoire.Soundness.lookup_of_mem MojoGrimoire.Soundness.lookup_append_out MojoGrimoire.Soundness.apart_of_mem MojoGrimoire.Soundness.ScalarFrame.envDistinct MojoGrimoire.Soundness.ScalarFrame.same_of_loc MojoGrimoire.Soundness.ScalarFrame.lookup (fingerprint := "16424235998079124361")
A name finds one of the bindings. When no two bindings share a name, each binding is the one its name finds, and a name that none of some new bindings has is found past them. Two bindings of different names, among bindings whose cells are pairwise apart, are in different cells. No two bindings of a frame share a name, two bindings of a frame in the same cell are the same, and each variable of a frame finds its own cell, whose contents agree with it.
:::

:::readable MojoGrimoire.Soundness.ScalarCell.overwrite MojoGrimoire.Soundness.ScalarFrame.overwrite MojoGrimoire.Soundness.ScalarFrame.push MojoGrimoire.Soundness.ScalarFrame.declare (fingerprint := "7585219830591984888")
A cell that held a scalar fits its variable when it comes to hold another scalar of the same type, so a frame is preserved by every overwrite of its store, such as a call leaves. Allocating at the end of the store preserves the existing cells, and binds a variable whose name the frame does not have to the newly allocated cell.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.exit (fingerprint := "12130599455385494982")
When a nested scope ends, dropping its leading variables and its new bindings preserves the frame of the outer scope, provided the remaining variables have the names of the outer variables, which name the outer bindings.
:::

:::readable MojoGrimoire.Soundness.ScalarRuns (fingerprint := "14871417666504549058")
*Definition: an expression that runs.* An expression runs at a type when, at every fuel at which every function is safe to call with less fuel and from every store that agrees with the frame, its value, its operand and its result are of that type and overwrite the store for the variables of the frame.
:::
