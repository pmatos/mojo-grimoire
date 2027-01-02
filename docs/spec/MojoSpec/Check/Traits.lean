import VersoManual
import MojoGrimoire.Check.Traits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Traits`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Declared traits: readable blocks" =>

:::moduleDocs
:::

The rules that the traits a struct declares set on its declaration, past
those of copying.

:::readable MojoGrimoire.Check.trivialTrait MojoGrimoire.Check.registerTrait MojoGrimoire.Check.checkTrivialDestructor MojoGrimoire.Check.registerPassableStruct MojoGrimoire.Check.checkRegisterField
*Rule: register-passable structs.* Each field must satisfy the register
trait of its struct (`checkRegisterField`). For `TrivialRegisterPassable`
the field must have a declarable type used by value, such as $`\mathsf{Int}`,
$`\mathsf{Bool}`, a vector, a thin function type or a struct
declaring that trait. For `RegisterPassable` the field may also be a
struct declaring `RegisterPassable` (`registerPassableStruct`), a view, or a `Variant` of such types. A String,
list or array satisfies neither trait, though a static tuple and a `StaticString` do. An optional value satisfies
`RegisterPassable` when what it holds does, and never `TrivialRegisterPassable`. A mismatch is `traitConformance`. A closure
declares nothing: what it captures tells whether it has these traits.

A struct declaring `TrivialRegisterPassable` is destroyed trivially.
Declaring a destructor, `__deinit__` or its older name `__del__`, also
breaks this trait, and so does a copy or a move initializer of its own. A struct
declaring `RegisterPassable` may have a destructor and a copy initializer, but no
move initializer. It is reported after field name conflicts and before
the destructor's shape, the initializers and the field types. The field
requirements come later in the declaration (`resolveStruct`).
:::

:::readable MojoGrimoire.Check.checkFieldEnds MojoGrimoire.Check.checkFieldMoves
*Rule: fields that cannot end or move.* A struct that is `Deinitable` and writes
no destructor destroys each of its fields, so none of them may lack
`Deinitable`. A struct that is `Movable` and writes no move initializer moves
each of its fields, and the initializer of `@fieldwise_init` moves or copies its
arguments into them, so none of them may lack `Movable`. Each such struct is
rejected as `recursiveStruct`. A type of tuples may name elements that lack `Movable`, as
`Tuple[Self, Self]` in a requirement of a trait: only making such a tuple needs it.
:::

:::readable MojoGrimoire.Check.registerOrigin
*Definition: parameters whose origins are rejected after name resolution.*
A `mut` or `var` parameter cannot supply an origin if its type is used
by value, including a thin function type, or its struct declares
`RegisterPassable`, or its type is a type parameter, which may stand for such a
struct. The last two also
rule out a `read` parameter. A `read` of a type used by value already
failed at the parameter's name. A `ref` argument supplies its origin
even for these types.
:::

:::readable MojoGrimoire.Check.defaultOther MojoGrimoire.Check.suppliedComparison MojoGrimoire.Check.comparisonShape MojoGrimoire.Check.traitComparison MojoGrimoire.Check.checkComparable MojoGrimoire.Check.suppliedMethod
*Comparison signatures.* The receiver and the other operand are both
`read` parameters of the struct's type. The Boolean result may be
written as a return type or an `out` parameter. Neither spelling adds
an operand. A raising method with this shape cannot fulfill the
nonraising requirement. A struct without `__lt__` of that signature fails with
`traitConformance` when it declares `Comparable` or a trait of the program that
inherits it; a trait itself owes nothing. Source members are checked before this requirement,
including the operand count of a declared operator. Methods supplied by
traits come after the source members. Their second operand has a name
reserved for that purpose.
:::

:::readable MojoGrimoire.Check.iterationErrors MojoGrimoire.Check.equalityEvents MojoGrimoire.Check.searchEvents MojoGrimoire.Check.derivedEqualities
*Instantiating equality.* The default equality operation requires each
field to conform to `Equatable`. It reports `traitConformance` when this
fails. Construction alone never instantiates it. A search calls the
element's `__eq__`. Derived equality and sequence equality test fields
and elements with `__ne__`, and the equality of a list borrows its
elements, which need not be copyable. The element comparison of a search
is instantiated first. A list's `index` borrows each element.
The methods `count` and `__contains__` of a list
then require copyable elements and report `violatedConstraint` if they
cannot be copied. The same constraint applies when instantiating the
borrowed forward iterator, of a list or of an array. The reverse method requires it at the call.
A consuming forward iterator needs only movable elements.
:::

:::readable MojoGrimoire.Check.displaces
*Definition: a default in the place of a method.* A method of a struct that differs
from the default of a trait only in that it raises gives way to the default in each
call.
:::

```pins
MojoGrimoire.Check.suppliedComparison 5329584035369738693

MojoGrimoire.Check.comparisonShape 3939840048201873703

MojoGrimoire.Check.trivialTrait 13609108610680532505

MojoGrimoire.Check.checkTrivialDestructor 9742492289978301405

MojoGrimoire.Check.registerPassableStruct 10139921266011760746

MojoGrimoire.Check.checkRegisterField 14536329775072004294

MojoGrimoire.Check.registerOrigin 4808087664886146748

MojoGrimoire.Check.defaultOther 687047613074208210

MojoGrimoire.Check.traitComparison 3737935649230713368

MojoGrimoire.Check.checkComparable 3092229582227999147

MojoGrimoire.Check.suppliedMethod 11092354847003299103

MojoGrimoire.Check.equalityEvents 4892917928511654778

MojoGrimoire.Check.searchEvents 14473121356328182809

MojoGrimoire.Check.derivedEqualities 15779056048834947500

MojoGrimoire.Check.iterationErrors 14452247331421215313

MojoGrimoire.Check.registerTrait 11000991477125962206

MojoGrimoire.Check.checkFieldEnds 8999435268097521845

MojoGrimoire.Check.checkFieldMoves 17150844619279048242

MojoGrimoire.Check.displaces 5937178512721494634
```
