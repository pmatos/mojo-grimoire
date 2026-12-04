import VersoManual
import MojoGrimoire.Soundness.ScalarLocals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing local declarations and assignments" =>

:::moduleDocs (fingerprint := "16700410665219326390")
:::

Each local declaration allocates a fresh scalar root. Assignment reuses an existing root.

:::readable MojoGrimoire.Soundness.scalarLocal MojoGrimoire.Soundness.ScalarCell.initial MojoGrimoire.Soundness.ScalarCell.blank MojoGrimoire.Soundness.blankScalar (fingerprint := "8636621087278803466")
A declaration with an initializer introduces a definitely full cell. A scalar declaration without an initializer creates a blank when evaluation completes.
:::

:::readable MojoGrimoire.Soundness.allocRoot MojoGrimoire.Soundness.declareSlot MojoGrimoire.Soundness.ScalarFrame.eval MojoGrimoire.Soundness.execScalarDecl (fingerprint := "4254016325845688120")
An initializer is evaluated in the previous scope. Successful allocation extends that scope by exactly the declared binding and assigns the new local a fresh root just past the end of the store, so no other cell changes.
:::

:::readable MojoGrimoire.Soundness.assignVariable MojoGrimoire.Soundness.ScalarCell.nonempty MojoGrimoire.Soundness.lookup_mem MojoGrimoire.Soundness.execScalarAssign (fingerprint := "1432121956998548112")
Assignment evaluates the right side, locates the target by name, stores the new value and destroys the old value if present. A nonempty scalar is complete even after conditional initialization. The resulting store agrees with the updated initialization facts. Only the cell of the target, one of the variables, changes.
:::
