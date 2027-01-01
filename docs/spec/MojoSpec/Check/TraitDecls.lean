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

:::readable MojoGrimoire.Core.StructDecl.requires
*Definition: requirements.* A method of a trait whose body is `...` is a
requirement, and any other is a default. A trait may have both under one name,
with other parameters, and several requirements of one name.
:::

:::readable MojoGrimoire.Check.findTrait MojoGrimoire.Check.traitClosure MojoGrimoire.Check.conformedTraits
*Definition: the traits a struct conforms to.* A struct conforms to each
trait of the program that it names, and to each trait that those inherit,
transitively, each counted once, nearest first. A name listed twice counts
once. A cycle of inheritance stops after as many steps as there are
declarations.
:::

:::readable MojoGrimoire.Check.convFits MojoGrimoire.Check.methodMarkers MojoGrimoire.Check.keywordsAgree MojoGrimoire.Check.withResult MojoGrimoire.Check.fitsRequirement
*Rule: a method that fits a requirement.* A method of the struct `S` fits
a requirement of the trait `K` when it has the requirement's name and as
many parameters, `self` included, each of the requirement's type with `K`
read as `S`, when it returns that type, when it raises only if the
requirement does, and errors of the same type, and when both or neither have
the conventions of C. The name of a parameter matters only when it is
keyword-only in the method or in the requirement: then both have the same
name there, keyword-only in both (`keywordsAgree`). A parameter `*xs` of one is a
parameter `*xs` of the other. Each parameter has the
requirement's convention, or `read` where the requirement's is `mut`, `ref` or
`var`: a method that only reads its argument can stand in for one that
changes or owns it, never the reverse. A result that either gives in an `out`
parameter counts as what it returns. A default value does not make an
extra parameter optional. `Self` in a struct with origin parameters is
the type with the struct's own origins, and fits `Self` in the trait.
:::

:::readable MojoGrimoire.Check.returnsOpenOrigin MojoGrimoire.Check.checkOpenOrigins
*Rule: a reference into a value of an open type.* A function that returns `ref[x]` for a parameter `x: T` or
`mut x: T`, where `T` is a type parameter, or `Self` in a trait, is `escapingReference`: a
register-passable type would have no memory there. A `ref` parameter has.
:::

:::readable MojoGrimoire.Check.preludeRequirement MojoGrimoire.Check.ownInits MojoGrimoire.Check.unmetOwn MojoGrimoire.Check.unmetTrait MojoGrimoire.Check.checkTraitRequirements
*Rule: a struct that does not conform.* The first struct, in the order of
the declarations, that conforms to a trait one of whose requirements none
of its methods fits is rejected with `traitConformance`, naming the first
such trait. These traits of the prelude require a method, and are named
before the traits of the program:

- `Sized` requires `def __len__(self) -> Int`.
- `Boolable` requires `def __bool__(self) -> Bool`.
- `Intable` requires `def __int__(self) -> Int`.
- `Floatable` requires `def __float__(self) -> Float64`.
- `Absable` requires `def __abs__(self) -> Self`.
- `Roundable` requires `def __round__(self) -> Self`.
- `Identifiable` requires `def __is__(self, other: Self) -> Bool`.
- `Writer` requires `def write_string(mut self, string: StringSpan)`.

A trait of the program with one of these names requires what it declares instead.

Under `SizedRaising`, `IntableRaising` and `FloatableRaising` the same method
may raise.
A default is not a requirement. An initializer
may be one: the struct meets it with one that it declares, or with the one that
`@fieldwise_init` gives. A static method with a first parameter of the type `Self` and a method
with that receiver count as the same, in the struct and in the trait. This comes once every body has
been through the type phase, and before the flow phase.
:::

:::readable MojoGrimoire.Check.givenRequirements MojoGrimoire.Check.givenBounds MojoGrimoire.Check.givenDecls MojoGrimoire.Check.nthName MojoGrimoire.Check.numbered MojoGrimoire.Check.fittingAt MojoGrimoire.Check.witnessAt? MojoGrimoire.Check.unmetGiven
*Rule: a trait that an extension gives.* Each method that the trait requires must be met by exactly one method,
of the struct or of that extension. One in another extension counts only against it, when that one gives the
trait too. The defaults of the trait are not taken, so an extension that gives `Writable` needs
`write_repr_to` beside `write_to`, and one that gives `Comparable` needs all four comparisons. A trait that another extension lists is met there. An extension that
stands where it can give nothing must not hold what its trait asks for, and the struct itself must have exactly one
method for each requirement.
:::

```pins
MojoGrimoire.Core.Ty.renameStruct 13177688727860745387

MojoGrimoire.Core.FnParams.renameStruct 2197987916526238715

MojoGrimoire.Check.findTrait 5411922023680976491

MojoGrimoire.Check.traitClosure 7202796651959273319

MojoGrimoire.Check.conformedTraits 7503962618449200070

MojoGrimoire.Check.convFits 13007924099969529379

MojoGrimoire.Check.fitsRequirement 13359121580600253438

MojoGrimoire.Check.preludeRequirement 9673658613408488376

MojoGrimoire.Check.unmetTrait 9076827959205809583

MojoGrimoire.Check.checkTraitRequirements 9574629499510513054

MojoGrimoire.Check.methodMarkers 1962634437350394372

MojoGrimoire.Check.keywordsAgree 14909114609476276628

MojoGrimoire.Check.ownInits 7867605602893106325

MojoGrimoire.Core.StructDecl.requires 13661659229713112754
MojoGrimoire.Check.returnsOpenOrigin 7720155788409568241
MojoGrimoire.Check.checkOpenOrigins 10151821756659548175
MojoGrimoire.Check.withResult 16408538584339071898

MojoGrimoire.Check.unmetOwn 9327981663221349866

MojoGrimoire.Check.givenRequirements 5247978542007040798

MojoGrimoire.Check.givenBounds 9182438964093336952

MojoGrimoire.Check.givenDecls 8754141318629061346

MojoGrimoire.Check.unmetGiven 11479153961222070938

MojoGrimoire.Check.nthName 901950696165853647

MojoGrimoire.Check.fittingAt 7325929241462138958

MojoGrimoire.Check.witnessAt? 5266202559706817816

MojoGrimoire.Check.numbered 4984498319481659083

```
