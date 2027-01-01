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
its result, its error and every type its body writes.
:::

:::readable MojoGrimoire.Parse.givesStatic MojoGrimoire.Parse.takenMethods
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

:::readable MojoGrimoire.Parse.inheritsTrivial MojoGrimoire.Parse.inheritedCopying
*Rule: copying through a trait.* A struct whose trait inherits
`ImplicitlyCopyable` or `Copyable` is copied so, as if it declared it. One whose
trait inherits `TrivialRegisterPassable` has all rules of that trait: it is copied
implicitly, each field must be such a type too, and it declares no `__deinit__`.
:::

:::readable MojoGrimoire.Parse.StructDecl.withTraitMethods MojoGrimoire.Parse.supplyTraitMethods
*Definition: the methods from traits, supplied.* Each struct and trait of
the program has the methods it takes after its own. They are not members
written in its body: a default is checked once, where its trait stands,
with the trait as the type of `self`, and runs on every struct that takes
it. A static default stays static. An `enum`, and a `union` that declares
`Equatable`, then has its `==` (`withCaseEquality`). Each struct that declares `Writable`
then has its writers (`withWriters`), and each that declares `Hashable` its
`__hash__` (`withHash`).
:::

```pins
MojoGrimoire.Parse.Place.renameStruct 17956734412541438709

MojoGrimoire.Parse.Expr.renameStruct 3493309043216575295

MojoGrimoire.Parse.Expr.listRenameStruct 11346344322861951489

MojoGrimoire.Parse.Stmt.renameStruct 8069337004947798853

MojoGrimoire.Parse.Stmt.blockRenameStruct 6510505268625417058

MojoGrimoire.Parse.FunDecl.renameStruct 7703946206069030717

MojoGrimoire.Parse.takenMethods 14607264953241692091

MojoGrimoire.Parse.inheritedCopying 9163637675302565884

MojoGrimoire.Parse.StructDecl.withTraitMethods 11183910935246857277

MojoGrimoire.Parse.supplyTraitMethods 14359371622066934857

MojoGrimoire.Parse.takenDecorators 6599089514566585586

MojoGrimoire.Parse.inheritsTrivial 7136917026550487242

MojoGrimoire.Parse.givesStatic 1451755050217041420

```
