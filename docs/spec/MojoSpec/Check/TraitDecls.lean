import VersoManual
import MojoGrimoire.Check.TraitDecls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.TraitDecls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Traits of a program: readable blocks" =>

:::moduleDocs
:::

A program may declare traits of its own. A trait lists methods that every
struct conforming to it must have, its requirements, and methods it gives
them, its defaults.

:::readable MojoGrimoire.Core.Ty.renameStruct MojoGrimoire.Core.FnParams.renameStruct
*Definition: a trait's type replaced.* In a trait, `self` and `Self` have
the trait's type, which stands for whichever struct conforms. Replacing it
by a struct's type, everywhere in a type, gives the type that the struct
sees: in its elements, its parameters and its result.
:::

:::readable MojoGrimoire.Check.findTrait MojoGrimoire.Check.traitClosure MojoGrimoire.Check.conformedTraits
*Definition: the traits a struct conforms to.* A struct conforms to each
trait of the program that it names, and to each trait that those inherit,
transitively, each counted once, nearest first. A name listed twice counts
once. A cycle of inheritance stops after as many steps as there are
declarations.
:::

:::readable MojoGrimoire.Check.convFits MojoGrimoire.Check.methodMarkers MojoGrimoire.Check.keywordsAgree MojoGrimoire.Check.fitsRequirement
*Rule: a method that fits a requirement.* A method of the struct `S` fits
a requirement of the trait `K` when it has the requirement's name and as
many parameters, `self` included, each of the requirement's type with `K`
read as `S`, when it returns that type, and when it raises only if the
requirement does. The name of a parameter matters only when it is
keyword-only in the method or in the requirement: then both have the same
name there, keyword-only in both (`keywordsAgree`). Each parameter has the
requirement's convention, or `read` where the requirement's is `mut` or
`var`: a method that only reads its argument can stand in for one that
changes or owns it, never the reverse. A default value does not make an
extra parameter optional.
:::

:::readable MojoGrimoire.Check.unmetTrait MojoGrimoire.Check.checkTraitRequirements
*Rule: a struct that does not conform.* The first struct, in the order of
the declarations, that conforms to a trait one of whose requirements none
of its methods fits is rejected with `traitConformance`, naming the first
such trait. A default is not a requirement. A static requirement is met
only by a static method, and any other only by a method that is not. This comes once every body has
been through the type phase, and before the flow phase.
:::

```pins
MojoGrimoire.Core.Ty.renameStruct 3908165401879067636

MojoGrimoire.Core.FnParams.renameStruct 13423824206316425087

MojoGrimoire.Check.findTrait 11191404363043613674

MojoGrimoire.Check.traitClosure 2927268412480783521

MojoGrimoire.Check.conformedTraits 6289487452668984726

MojoGrimoire.Check.convFits 11347102280715241363

MojoGrimoire.Check.fitsRequirement 14244709935892736954

MojoGrimoire.Check.unmetTrait 265388998983684762

MojoGrimoire.Check.checkTraitRequirements 5795119819187604729

MojoGrimoire.Check.methodMarkers 8466181111845519345

MojoGrimoire.Check.keywordsAgree 13414277781485808399
```
