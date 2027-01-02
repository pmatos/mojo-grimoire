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

:::readable MojoGrimoire.Check.checkDistinct MojoGrimoire.Check.checkFileNames MojoGrimoire.Check.checkFieldNames
*Rule: declarations.* Names that must be unique are rejected when one
repeats. In a file no struct has the name of another struct or of a function,
and no declaration is named `std`, the name that every file has for the
standard library (`checkFileNames`). A struct's fields have distinct names, and no method, initializer or
destructor of a struct has the name of one of its fields (`checkFieldNames`). The conventions of each declaration's parameters are checked on
the declaration alone (`MojoGrimoire.Check.Shape`).
:::

:::readable MojoGrimoire.Check.checkSignature
*Rule: signatures.* A function's parameters have distinct names and
declarable types (`validParam`), and its result type is declarable or $`\mathsf{None}`;
a type in which a variable hides a name is `valueAsType`, and a type that
names a struct the program does not declare is `unknownVariable`.
So is an origin in one of these types that names neither a parameter nor an
origin parameter. A result that leaves out an origin is `invalidType`.
:::

:::readable MojoGrimoire.Check.listsItself MojoGrimoire.Check.listedError? MojoGrimoire.Check.checkTraitNames
*Rule: a struct's conformances.* Each trait a struct declares is a trait
of the prelude (`preludeTraits`) or of the program. The first one, in the
order written, that is not is `traitConformance` when it names a type, a
struct of the program or a type of the prelude such as `Int`, since only
a trait can be conformed to. A struct that names itself, or another whose list leads
back to it (`listsItself`), is `recursiveStruct` instead, and a generic type without its
arguments, `struct S(Dict)`, `invalidType`; a function or another value has the error
it has in any type place (`nameError`). A type with its arguments, `struct S(List[Int])`,
is `traitConformance` too, a trait with arguments `notAList`, and a value, `struct S(1)`,
`valueAsType` (`listedError?`). A name of nothing, also in one of these, is
`unknownVariable`, as Mojo reports "use of unknown
declaration" for it; `_` is one, which Mojo reports as a read of the
discard pattern. The traits a trait refines follow the same rule, and so
do the bounds of a type parameter, its archetype's traits, except that a
type there is a value where a trait is expected, `valueAsType`. After other traits, as in
`P & Int`, it is an operand of `&` that the combination before it has no operator
for, `missingMethod`. The conformances are checked when the struct is
resolved, before its fields. The name after `not` follows the same rule, and
only `Movable` and `Deinitable` can stand there.
:::

:::readable MojoGrimoire.Check.checkExplicitDestroy MojoGrimoire.Check.listsClash MojoGrimoire.Check.checkConformances
*Rule: opting out of a trait.* Every struct is `Movable` and `Deinitable`,
unless its list says `not Movable` or `not Deinitable`. An entry may give a
message for the errors about it, `not Deinitable else "close it"`. A list may
not opt out of a trait twice, nor out of one that it names or that a trait it
names inherits: `struct S(Copyable, not Movable)` is `traitConformance`.

`@explicit_destroy("close it")` gives the message in place of the entry. It
needs one string and, on a struct, an entry `not Deinitable` that has no
message of its own, or it is `invalidDecorator`. This is checked before the
names in the list, and a trait that inherits itself, `recursiveStruct`, before that.
:::

:::readable MojoGrimoire.Check.containerStruct MojoGrimoire.Check.nestedContainer MojoGrimoire.Check.paramStruct
*Rule: the struct a parameter reaches.* In a free function or an
initializer a list or array of a struct, at any depth, reaches the
struct. For `mut`, `var` and `ref`, it takes at least two layers of lists
or arrays. So `mut x: Array[List[Pair], 2]` reaches `Pair`, while
`mut x: List[Pair]` and `x: Pair` reach no struct declaration.
A pointer to a list or an array reaches what that list or array does, and one to
a struct reaches nothing.
:::

:::readable MojoGrimoire.Check.DeclChecks MojoGrimoire.Check.overloadKind MojoGrimoire.Check.initSignature MojoGrimoire.Check.initParams MojoGrimoire.Check.checkInits MojoGrimoire.Check.checkInitDecls
*Rule: a struct's initializers.* The decorators of the initializers that copy and move are
checked after all others. A struct's initializers, the earlier
ones and the last, are checked in the order they are declared, each whole
before the next. Each one's first parameter is `out self` of the struct's
type and it has no result (`initReceiver`), and at most one later
parameter is `out`. Then its parameters, one at a time: each one's type is
declarable. A `deinit` parameter gives `invalidSelf` for a type other
than the enclosing struct and `invalidConvention` for the struct itself.
For other conventions the struct the parameter
reaches is resolved, then its name must differ from every earlier
parameter's (`initParams`). A struct reached up to the first error in the
declaration can therefore give an earlier error of its own
(`DeclChecks`). So
`(out self, x: Int, x: Nope)` names an unknown type, and
`(out self, x: Int, x: Int, deinit y: Int)` repeats `x`. Then its
signature repeats none of the earlier initializers': two initializers
repeat one signature when their parameters but the `out` ones match in
order, in type and in the kind of their convention, which takes `read`
and `mut` as one and `var` and `deinit` as one (`initSignature`,
`overloadKind`), and in the name of each parameter that only its name
gives an argument, and both or neither take any number of arguments at the
same place; that is `duplicate`, at the second. Other names, and
the results, make no difference. So `(out self, n: Int)` and
`(out self, *, n: Int)` are two initializers, and `(out self, m: Int)`
repeats the first. The decorators of an initializer are checked last
(`allDecorators`), before the next initializer. One of an extension repeats only those of the same
extension.
:::

:::readable MojoGrimoire.Check.checkDelCount MojoGrimoire.Check.checkFieldDecls MojoGrimoire.Check.checkCopyField
*Rule: a struct's declaration.* A struct's declaration is checked in
this order: its fields have distinct names and no method has a field's
name, its destructor has the shape of a destructor
(`checkDeinitShape`) and is declared once (`checkDelCount`), its initializers are checked
(`checkInitDecls`), and then its fields have declarable types, in their
order (`checkFieldTypes`). So an initializer's error comes before a field's unknown type,
wherever the field stands, and a destructor's shape before both. A struct
whose values a trait makes copyable, explicitly or implicitly, has the
method `copy`, so a field named `copy` redefines it, `duplicate`
(`checkCopyField`).
:::

```pins
MojoGrimoire.Check.checkDistinct 4570307363609692942

MojoGrimoire.Check.checkFieldNames 11235060014144060482

MojoGrimoire.Check.checkSignature 183645402091210820

MojoGrimoire.Check.checkConformances 9495136074977550438

MojoGrimoire.Check.containerStruct 14167890282955224465

MojoGrimoire.Check.nestedContainer 15257486730128099263

MojoGrimoire.Check.paramStruct 2080341942249607012

MojoGrimoire.Check.DeclChecks 2546371346932652264

MojoGrimoire.Check.overloadKind 3920820879573277029

MojoGrimoire.Check.initSignature 12504770562704062118

MojoGrimoire.Check.initParams 12780984065725115411

MojoGrimoire.Check.checkInits 1661211000878010274

MojoGrimoire.Check.checkInitDecls 746658408930019382

MojoGrimoire.Check.checkDelCount 830814645139354052

MojoGrimoire.Check.checkFieldDecls 9864320033050152003

MojoGrimoire.Check.checkCopyField 290818496782107430

MojoGrimoire.Check.checkExplicitDestroy 1660528268926245623

MojoGrimoire.Check.listsClash 5948642842157557419

MojoGrimoire.Check.checkFileNames 9724492457314177438

MojoGrimoire.Check.checkTraitNames 14986681624459151229

MojoGrimoire.Check.listsItself 10202658918117921990

MojoGrimoire.Check.listedError? 1371208922456299861
```
