import VersoManual
import MojoGrimoire.Check.Declarations
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Declarations`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Declarations: readable blocks" =>

:::moduleDocs
:::

The checks of declarations made as they are resolved, before any body:
names that must be distinct, a function's signature, and a struct's
conformances, fields and initializers.

:::readable MojoGrimoire.Check.checkDistinct MojoGrimoire.Check.checkFieldNames
*Rule: declarations.* Names that must be unique are rejected when one
repeats: a struct's fields have distinct names, and no method of a struct
has the name of one of its fields (`checkFieldNames`). The conventions of each declaration's parameters are checked on
the declaration alone (`MojoGrimoire.Check.Shape`).
:::

:::readable MojoGrimoire.Check.checkSignature
*Rule: signatures.* A function's parameters have distinct names and
declarable types, and its result type is declarable or $`\mathsf{None}`;
a type in which a variable hides a name is `valueAsType`, and a type that
names a struct the program does not declare is `unknownVariable`.
:::

:::readable MojoGrimoire.Check.checkConformances
*Rule: a struct's conformances.* Each trait a struct declares is a trait
of the prelude (`preludeTraits`). The first one, in the order written,
that is not is `unknownVariable`, as Mojo reports "use of unknown
declaration" for it; `_` is one, which Mojo reports as a read of the
discard pattern. The conformances are checked when the struct is
resolved, before its fields.
:::

:::readable MojoGrimoire.Check.overloadKind MojoGrimoire.Check.initSignature MojoGrimoire.Check.initParams MojoGrimoire.Check.checkInits MojoGrimoire.Check.checkInitDecls
*Rule: a struct's initializers.* A struct's initializers, the earlier
ones and the last, are checked in the order they are declared, each whole
before the next. Each one's first parameter is `out self` of the struct's
type and it has no result (`initReceiver`), and at most one later
parameter is `out`. Then its parameters, one at a time: each one's type is
declarable, then its convention is not `deinit`, then its name is not
the name of an earlier parameter (`initParams`). So
`(out self, x: Int, x: Nope)` names an unknown type, and
`(out self, x: Int, x: Int, deinit y: Int)` repeats `x`. Then its
signature repeats none of the earlier initializers': two initializers
repeat one signature when their parameters but the `out` ones match in
order, in type and in the kind of their convention, which takes `read`
and `mut` as one and `var` and `deinit` as one (`initSignature`,
`overloadKind`), whatever their names and results; that is `duplicate`,
at the second.
:::

:::readable MojoGrimoire.Check.checkDelCount MojoGrimoire.Check.checkFieldDecls MojoGrimoire.Check.checkCopyField
*Rule: a struct's declaration.* A struct's declaration is checked in
this order: its fields have distinct names and no method has a field's
name, its destructor has the shape of a destructor
(`checkDeinitShape`) and is declared once (`checkDelCount`), its initializers are checked
(`checkInitDecls`), and then its fields have declarable types, in their
order. So an initializer's error comes before a field's unknown type,
wherever the field stands, and a destructor's shape before both. A struct
whose values a trait makes copyable, explicitly or implicitly, has the
method `copy`, so a field named `copy` redefines it, `duplicate`
(`checkCopyField`).
:::

```pins
MojoGrimoire.Check.checkDistinct 11816127125804813338

MojoGrimoire.Check.checkFieldNames 9882130368146305851

MojoGrimoire.Check.checkSignature 9849106702708647902

MojoGrimoire.Check.checkConformances 2984589584430121933

MojoGrimoire.Check.overloadKind 7576087872825368724

MojoGrimoire.Check.initSignature 10262873763747649089

MojoGrimoire.Check.initParams 10963002506425431119

MojoGrimoire.Check.checkInits 14111930639857716242

MojoGrimoire.Check.checkInitDecls 10395593453756426480

MojoGrimoire.Check.checkDelCount 8709068749736729683

MojoGrimoire.Check.checkFieldDecls 2291766228320035606

MojoGrimoire.Check.checkCopyField 3576141401962622404
```
