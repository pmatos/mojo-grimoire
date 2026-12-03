import VersoManual
import MojoGrimoire.Soundness.ScalarLocals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing local declarations and assignments" =>

:::moduleDocs (fingerprint := "17965723726534988052")
:::

:::readable MojoGrimoire.Soundness.scalarLocal MojoGrimoire.Soundness.ScalarCell.initial MojoGrimoire.Soundness.ScalarCell.blank MojoGrimoire.Soundness.blankScalar (fingerprint := "8636621087278803466")
An owned declaration with an initializer is definitely full. A scalar declaration without one starts with a blank. The interpreter constructs the blank at every fuel setting where the operation completes.
:::

:::readable MojoGrimoire.Soundness.allocRoot MojoGrimoire.Soundness.declareSlot MojoGrimoire.Soundness.ScalarFrame.eval MojoGrimoire.Soundness.execScalarDecl (fingerprint := "3155379955892316452")
The interpreter allocates a fresh root for a local. When present, a typed initializer is evaluated in the old frame before allocation. The resulting environment extends the old one by exactly the declared binding.
:::

:::readable MojoGrimoire.Soundness.assignVariable MojoGrimoire.Soundness.ScalarCell.nonempty MojoGrimoire.Soundness.execScalarAssign (fingerprint := "12456855815616222442")
An assignment evaluates its right side and locates the target by name. It stores the new value and destroys the old value if present. A nonempty scalar is complete even after conditional initialization. The updated checker frame agrees with the resulting store.
:::
