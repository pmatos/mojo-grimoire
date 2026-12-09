import VersoManual
import MojoGrimoire.Soundness.ScalarLocals
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing local declarations and assignments" =>

:::moduleDocs
:::

Each local declaration allocates a fresh root. Assignment reuses an existing root.

:::readable MojoGrimoire.Soundness.scalarLocal MojoGrimoire.Soundness.ScalarCell.initial MojoGrimoire.Soundness.ScalarCell.blank MojoGrimoire.Soundness.blankLocal
A declaration with an initializer of a local's type introduces a definitely full cell. A declaration of a local's type without an initializer creates a blank when evaluation completes.
:::

:::readable MojoGrimoire.Soundness.declareSlot MojoGrimoire.Soundness.ScalarFrame.eval MojoGrimoire.Soundness.execDecl
A declaration is of a scalar or of a list of scalars, and its initializer, if any, gives a value of that type. An initializer is evaluated in the previous scope; it may call functions, which add cells and may overwrite the scalars of variables passed `mut`. Successful allocation extends that scope by exactly the declared binding and assigns the new local a fresh root just past the end of the store, so every other cell keeps its contents.
:::

:::readable MojoGrimoire.Soundness.assignVariable MojoGrimoire.Soundness.ScalarCell.nonempty MojoGrimoire.Soundness.execScalarAssign
Assignment to a variable, owned or a `mut` parameter, evaluates the right side, which may call functions, then locates the target by name, stores the new value and destroys the old value if present. A nonempty cell holds a complete value of its variable's type even after conditional initialization. The resulting store agrees with the updated initialization facts. No cell outside those of the variables changes.
:::

```pins
MojoGrimoire.Soundness.scalarLocal 4909919056495272544

MojoGrimoire.Soundness.ScalarCell.initial 12973384590489652456

MojoGrimoire.Soundness.ScalarCell.blank 16977933889436866783

MojoGrimoire.Soundness.blankLocal 13049803193425804079

MojoGrimoire.Soundness.declareSlot 15670114340759099360

MojoGrimoire.Soundness.ScalarFrame.eval 1815378300369880216

MojoGrimoire.Soundness.execDecl 16371863441963548908

MojoGrimoire.Soundness.assignVariable 328684931944280344

MojoGrimoire.Soundness.ScalarCell.nonempty 12722426271094584813

MojoGrimoire.Soundness.execScalarAssign 6446281527708172994
```
