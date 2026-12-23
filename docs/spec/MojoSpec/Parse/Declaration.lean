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

:::moduleDocs
:::

How the subset reads the declarations of one name: what tells them apart,
when Mojo accepts one alone, and when it rejects two as a redefinition.

:::readable MojoGrimoire.Parse.overloadKind MojoGrimoire.Parse.Declared.ty MojoGrimoire.Parse.Declared.signature MojoGrimoire.Parse.Declared.sameName MojoGrimoire.Parse.Declared.selfValid MojoGrimoire.Parse.Declared.valid (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Definition: signatures and validity.* Two declarations of one name in
one scope match when their parameters but the `out` ones match in order,
in type, with `Self` as the struct, and in the kind of their convention:
`imm` and `mut` are one kind, `var` and `deinit` another, and `ref` a
third. Names and results are not part of a signature.

A declaration is valid alone when its parameters have distinct
names; its parameters and its result have types of the program, which
`Self` outside a struct, `List[None]` and a function are not; it has one
`out` parameter at most, and none beside a result; a `deinit` parameter
only in a method, of its struct's type; a later `out self` only in
`__init__`. An initializer starts with `out self`. In an ordinary
method the first input must have the struct's type, regardless of its
name. A result can precede this input (`selfValid`). An origin
names parameters passed as locations. An operator method satisfies
its bounds on the number of operands and meets its result requirement.
An in-place method returns nothing. No result in the subset satisfies
`__mlir_i1__`. A declaration that fails these checks is no valid overload.
If validation is stricter for one declaration, its name stays in the
subset and keeps that error.

:::

```pins
MojoGrimoire.Parse.overloadKind 3701804115558699920

MojoGrimoire.Parse.Declared.ty 12533863938375618372

MojoGrimoire.Parse.Declared.signature 11514500610634879047

MojoGrimoire.Parse.Declared.sameName 12349707371772828412

MojoGrimoire.Parse.Declared.selfValid 18432355740693751414

MojoGrimoire.Parse.Declared.valid 13932652708312653598

MojoGrimoire.Check.operatorArity 10672225867324391013

MojoGrimoire.Check.operatorMisfit 17224459516002925283
```
