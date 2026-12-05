import VersoManual
import MojoGrimoire.Soundness.ScalarLocals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing local declarations and assignments" =>

:::moduleDocs (fingerprint := "4794449542944608389")
:::

Each local declaration allocates a fresh scalar root. Assignment reuses an existing root.

:::readable MojoGrimoire.Soundness.scalarLocal MojoGrimoire.Soundness.ScalarCell.initial MojoGrimoire.Soundness.ScalarCell.blank MojoGrimoire.Soundness.blankScalar (fingerprint := "8636621087278803466")
A declaration with an initializer introduces a definitely full cell. A scalar declaration without an initializer creates a blank when evaluation completes.
:::

:::readable MojoGrimoire.Soundness.allocRoot MojoGrimoire.Soundness.declareSlot MojoGrimoire.Soundness.ScalarFrame.eval MojoGrimoire.Soundness.execScalarDecl (fingerprint := "16113945398225830540")
An initializer is evaluated in the previous scope; it may call functions, which only add cells. Successful allocation extends that scope by exactly the declared binding and assigns the new local a fresh root just past the end of the store, so every other cell keeps its contents.
:::

:::readable MojoGrimoire.Soundness.assignVariable MojoGrimoire.Soundness.ScalarCell.nonempty MojoGrimoire.Soundness.lookup_mem MojoGrimoire.Soundness.execScalarAssign (fingerprint := "10631374480858184223")
Assignment evaluates the right side, which may call functions, then locates the target by name, stores the new value and destroys the old value if present. A nonempty scalar is complete even after conditional initialization. The resulting store agrees with the updated initialization facts. No cell outside those of the variables changes.
:::
