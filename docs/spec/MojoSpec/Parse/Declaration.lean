import VersoManual
import MojoGrimoire.Parse.Declaration
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Declaration` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Declarations: signatures and validity" =>

:::moduleDocs (fingerprint := "5350786192372882487")
:::

How the subset reads the declarations of one name: what tells them apart,
when Mojo accepts one alone, and when it rejects two as a redefinition.

:::readable MojoGrimoire.Parse.overloadKind MojoGrimoire.Parse.Declared.ty MojoGrimoire.Parse.Declared.signature MojoGrimoire.Parse.Declared.sameName MojoGrimoire.Parse.Declared.selfValid MojoGrimoire.Parse.Declared.valid MojoGrimoire.Parse.Declared.deinitShape MojoGrimoire.Parse.destructorRepeated (fingerprint := "12822620666474198171")
*Definition: signatures and validity.* Two declarations of one name in
one scope match when their parameters but the `out` ones match in order,
in type, with `Self` as the struct, and in the kind of their convention:
`imm` and `mut` are one kind, `var` and `deinit` another, and `ref` a
third. Names and results are not compared.

A declaration is valid alone when its parameters have distinct
names; its parameters and its result have types of the program, which
`Self` outside a struct, `List[None]` and a function are not; it has one
`out` parameter at most, and none beside a result; a `deinit` parameter
only in a method, of its struct's type; a later `out self` only in
`__init__`; a method's first parameter is its `self`, of its struct's
type, `out` in `__init__`, and of another convention elsewhere or `out`
with no result and a parameter after it of the struct's type, which is its
self argument (`selfValid`); an origin
names parameters passed as locations; and an operator method has its
operator's number of operands. Where validation is stricter than this
in one of them, the name keeps validation's error, and is not outside
the subset.

A destructor has the shape Mojo accepts alone when it takes one `deinit`
parameter of its struct, whatever its name, and returns nothing
(`Declared.deinitShape`). A struct that declares two such destructors
declares one twice (`destructorRepeated`), which validation reports as a
redefinition.
:::
