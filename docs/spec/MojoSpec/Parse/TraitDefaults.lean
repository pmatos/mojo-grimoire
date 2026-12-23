import VersoManual
import MojoGrimoire.Parse.TraitDefaults
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.TraitDefaults` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Methods from traits: readable blocks" =>

:::moduleDocs
:::

A struct has the defaults of the traits it conforms to, and a trait has
the methods of the traits it inherits.

:::readable MojoGrimoire.Parse.Place.renameStruct MojoGrimoire.Parse.Expr.renameStruct MojoGrimoire.Parse.Expr.listRenameStruct MojoGrimoire.Parse.Stmt.renameStruct MojoGrimoire.Parse.Stmt.blockRenameStruct MojoGrimoire.Parse.FunDecl.renameStruct
*Definition: a method of a trait, as a method of another declaration.*
The trait's type is replaced by the other's in the method's parameters,
its result and every type its body writes.
:::

:::readable MojoGrimoire.Parse.takenMethods
*Rule: the methods a declaration takes.* A struct takes each default of the
traits it conforms to, nearest trait first, unless it declares a method of
that name or an earlier trait gave one. A trait takes the requirements of
the traits it inherits too, which stay requirements, so that its defaults
may call them.
:::

:::readable MojoGrimoire.Parse.takenDecorators
*Definition: the decorators of taken methods.* A default that a declaration takes
keeps its decorators.
:::

:::readable MojoGrimoire.Parse.inheritedCopying
*Rule: copying through a trait.* A struct whose trait inherits
`ImplicitlyCopyable` or `Copyable` is copied so, as if it declared it.
:::

:::readable MojoGrimoire.Parse.StructDecl.withTraitMethods MojoGrimoire.Parse.supplyTraitMethods
*Definition: the methods from traits, supplied.* Each struct and trait of
the program has the methods it takes after its own. They are not members
written in its body: a default is checked once, where its trait stands,
with the trait as the type of `self`, and runs on every struct that takes
it. A static default stays static. Each struct that declares `Writable`
then has its writers (`withWriters`), and each that declares `Hashable` its
`__hash__` (`withHash`).
:::

```pins
MojoGrimoire.Parse.Place.renameStruct 15138590601652891157

MojoGrimoire.Parse.Expr.renameStruct 1599527209467743537

MojoGrimoire.Parse.Expr.listRenameStruct 14519489697112020310

MojoGrimoire.Parse.Stmt.renameStruct 7901131779322179207

MojoGrimoire.Parse.Stmt.blockRenameStruct 14391922091505853910

MojoGrimoire.Parse.FunDecl.renameStruct 8278050197169891820

MojoGrimoire.Parse.takenMethods 9216102122841732032

MojoGrimoire.Parse.inheritedCopying 15017684713270693338

MojoGrimoire.Parse.StructDecl.withTraitMethods 14431721787205125479

MojoGrimoire.Parse.supplyTraitMethods 11409554401620907341

MojoGrimoire.Parse.takenDecorators 9299183850016117797
```
