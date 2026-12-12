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
A declaration of a name other than `_` is of a scalar or of a list of scalars, and its initializer, if any, gives a value of that type. An initializer is evaluated in the previous scope; it may call functions, which add cells and may overwrite the scalars of variables passed `mut`. Successful allocation extends that scope by exactly the declared binding and assigns the new local a fresh root just past the end of the store, so every other cell keeps its contents.
:::

:::readable MojoGrimoire.Soundness.assignVariable MojoGrimoire.Soundness.ScalarCell.nonempty MojoGrimoire.Soundness.execScalarAssign
Assignment to a variable, owned or a `mut` parameter, evaluates the right side, which may call functions, then locates the target by name, stores the new value and destroys the old value if present. Such a variable shares its cell with no other variable that is no reference. A nonempty cell holds a complete value of its variable's type even after conditional initialization. The resulting store agrees with the updated initialization facts. No cell outside those of the variables changes.
:::

:::readable MojoGrimoire.Soundness.execStmt_decl MojoGrimoire.Soundness.execLocalDecl MojoGrimoire.Soundness.execLocalAssign
A declaration of a name other than `_` binds it to a new cell. An initializer may change an existing list local as well as scalar cells. Allocation extends the resulting frame. A whole-local assignment, to an owned variable or a `mut` parameter, fills the destination in the resulting frame and destroys its old value when present.
:::

:::readable MojoGrimoire.Soundness.destroyScalars MojoGrimoire.Soundness.destroyLocal
Destroying the scalars of a list one by one, and destroying a local's value, change nothing, and may exhaust the fuel or the depth.
:::

```pins
MojoGrimoire.Soundness.destroyLocal 5010813409047203977

MojoGrimoire.Soundness.destroyScalars 12230639135738723350

MojoGrimoire.Soundness.scalarLocal 4909919056495272544

MojoGrimoire.Soundness.ScalarCell.initial 12973384590489652456

MojoGrimoire.Soundness.ScalarCell.blank 16977933889436866783

MojoGrimoire.Soundness.blankLocal 13049803193425804079

MojoGrimoire.Soundness.declareSlot 2603304963552123223

MojoGrimoire.Soundness.ScalarFrame.eval 5932647553129177487

MojoGrimoire.Soundness.execDecl 4658449178153563170

MojoGrimoire.Soundness.assignVariable 328684931944280344

MojoGrimoire.Soundness.ScalarCell.nonempty 12722426271094584813

MojoGrimoire.Soundness.execScalarAssign 11860245517894968744

MojoGrimoire.Soundness.execStmt_decl 7719098064871977493

MojoGrimoire.Soundness.execLocalDecl 8983595887450236968

MojoGrimoire.Soundness.execLocalAssign 114712502096419671
```
