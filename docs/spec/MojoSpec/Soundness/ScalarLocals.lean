import VersoManual
import MojoGrimoire.Soundness.ScalarLocals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing local declarations and assignments" =>

:::moduleDocs (fingerprint := "524442751076356375")
:::

Each local declaration allocates a fresh root. Assignment reuses an existing root.

:::readable MojoGrimoire.Soundness.scalarLocal MojoGrimoire.Soundness.ScalarCell.initial MojoGrimoire.Soundness.ScalarCell.blank MojoGrimoire.Soundness.blankLocal (fingerprint := "15794379006027327435")
A declaration with an initializer of a local's type introduces a definitely full cell. A declaration of a local's type without an initializer creates a blank when evaluation completes.
:::

:::readable MojoGrimoire.Soundness.declareSlot MojoGrimoire.Soundness.ScalarFrame.eval MojoGrimoire.Soundness.execDecl (fingerprint := "8045884023051723952")
A declaration is of a scalar or of a list of scalars, and its initializer, if any, gives a value of that type. An initializer is evaluated in the previous scope; it may call functions, which add cells and may overwrite the scalars of variables passed `mut`. Successful allocation extends that scope by exactly the declared binding and assigns the new local a fresh root just past the end of the store, so every other cell keeps its contents.
:::

:::readable MojoGrimoire.Soundness.assignVariable MojoGrimoire.Soundness.ScalarCell.nonempty MojoGrimoire.Soundness.execScalarAssign (fingerprint := "5266184835533844376")
Assignment to a variable, owned or a `mut` parameter, evaluates the right side, which may call functions, then locates the target by name, stores the new value and destroys the old value if present. Such a variable shares its cell with no other variable that is no reference. A nonempty cell holds a complete value of its variable's type even after conditional initialization. The resulting store agrees with the updated initialization facts. No cell outside those of the variables changes.
:::

:::readable MojoGrimoire.Soundness.execLocalDecl MojoGrimoire.Soundness.execLocalAssign (fingerprint := "9059293531897553035")
An initializer may change an existing list local as well as scalar cells. Allocation extends the resulting frame. A whole-local assignment, to an owned variable or a `mut` parameter, fills the destination in the resulting frame and destroys its old value when present.
:::
