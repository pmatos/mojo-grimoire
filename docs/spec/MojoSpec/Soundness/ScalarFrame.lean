import VersoManual
import MojoGrimoire.Soundness.ScalarFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar local frames" =>

:::moduleDocs (fingerprint := "4661078139728020206")
:::

Each scalar variable, an owned local or a parameter passed by value, has its own root in the store. A frame relates those cells to the initialization facts for the variables in scope. It relates the variables to their bindings by name, not by position, since the parameters of a function are bound in the reverse of the order in which they are listed.

:::readable MojoGrimoire.Soundness.scalarBinding MojoGrimoire.Soundness.varBinding MojoGrimoire.Soundness.varBinding_owned MojoGrimoire.Soundness.ScalarCell MojoGrimoire.Soundness.ScalarFrame MojoGrimoire.Soundness.ScalarFrame.nil (fingerprint := "16996520318788417487")
*Definition: a scalar frame.* A variable is bound at the root of its cell, and the binding is owned when the variable is: an owned variable has an owned binding. A scalar cell belongs to an `Int` or `Bool` variable, owned or read-only, and holds a blank or a complete value of the variable's type. Definite initialization and definite emptiness each restrict its contents. In a frame, the variables and the bindings name the same variables, in any order, and no name twice; each variable is bound at the root of a cell of its own, allocated in the store, whose contents agree with the variable. No variables and no bindings form a frame.
:::

:::readable MojoGrimoire.Soundness.lookup_mem MojoGrimoire.Soundness.lookup_of_mem MojoGrimoire.Soundness.lookup_append_out MojoGrimoire.Soundness.apart_of_mem MojoGrimoire.Soundness.ScalarFrame.envDistinct MojoGrimoire.Soundness.ScalarFrame.lookup (fingerprint := "7814234416121847009")
A name finds one of the bindings. When no two bindings share a name, each binding is the one its name finds, and a name that none of some new bindings has is found past them. Two bindings of different names, among bindings whose cells are pairwise apart, are in different cells. No two bindings of a frame share a name, and each variable of a frame finds its own cell, whose contents agree with it.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.keep MojoGrimoire.Soundness.ScalarFrame.extend MojoGrimoire.Soundness.ScalarFrame.push MojoGrimoire.Soundness.ScalarFrame.declare (fingerprint := "13360110676130518748")
A frame is preserved by store changes that leave its cells untouched, and so by every extension of its store, such as a call leaves. Allocating at the end of the store preserves the existing cells, and binds a variable whose name the frame does not have to the newly allocated cell.
:::

:::readable MojoGrimoire.Soundness.ScalarFrame.exit (fingerprint := "12130599455385494982")
When a nested scope ends, dropping its leading variables and its new bindings preserves the frame of the outer scope, provided the remaining variables have the names of the outer variables, which name the outer bindings.
:::

:::readable MojoGrimoire.Soundness.ScalarRuns (fingerprint := "14871417666504549058")
*Definition: an expression that runs.* An expression runs at a type when, at every fuel at which every function is safe to call with less fuel and from every store that agrees with the frame, its value, its operand and its result are of that type and keep every cell of the store.
:::
