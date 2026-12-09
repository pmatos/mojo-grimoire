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

:::moduleDocs (fingerprint := "5281061570472843257")
:::

The checks of declarations made as they are resolved, before any body:
names that must be distinct, a function's signature, and a struct's
fields and initializers.

:::readable MojoGrimoire.Check.checkDistinct MojoGrimoire.Check.checkFieldNames (fingerprint := "15764301707396121594")
*Rule: declarations.* Names that must be unique are rejected when one
repeats: a struct's fields have distinct names, and no method of a struct
has the name of one of its fields (`checkFieldNames`). The conventions of each declaration's parameters are checked on
the declaration alone (`MojoGrimoire.Check.Shape`).
:::

:::readable MojoGrimoire.Check.checkSignature (fingerprint := "9849106702708647902")
*Rule: signatures.* A function's parameters have distinct names and
declarable types, and its result type is declarable or $`\mathsf{None}`;
a type in which a variable hides a name is `valueAsType`, and a type that
names a struct the program does not declare is `unknownVariable`.
:::

:::readable MojoGrimoire.Check.checkFieldDecls MojoGrimoire.Check.overloadKind MojoGrimoire.Check.initSignature MojoGrimoire.Check.repeatedInit MojoGrimoire.Check.checkCopyField MojoGrimoire.Check.checkInitList MojoGrimoire.Check.checkInitDecls (fingerprint := "15343930830887034273")
*Rule: a struct's fields and initializers.* A struct's fields have
distinct names, no method has a field's name, its destructor has the
shape of a destructor (`checkDeinitShape`), and no initializer repeats the
signature of another (`repeatedInit`). Two initializers, each with the
shape and signature of an initializer, repeat one signature when their
parameters but the `out` ones match in order, in type and in the kind of
their convention, which takes `read` and `mut` as one and `var` and
`deinit` as one (`initSignature`, `overloadKind`), whatever their names:
that is `duplicate`. The destructor comes before the field types, since
Mojo reports a destructor's shape when it resolves the struct, before it
resolves a field's type, and so does a repeated initializer. Its fields
have declarable types. The signature and shape of each of its
initializers are checked in the order they are declared
(`checkInitDecls`): `out self` of the struct's type, then parameters of
declarable types with distinct names, and no result. The destructor
declarations, kept beside the replaced initializers, are no initializers:
each is checked for its own shape. A struct whose values a trait makes
copyable, explicitly or implicitly, has the method `copy`, so a field
named `copy` redefines it, `duplicate` (`checkCopyField`).
:::
