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

:::readable MojoGrimoire.Check.trivialTrait MojoGrimoire.Check.checkTrivialDestructor MojoGrimoire.Check.passedInRegisters MojoGrimoire.Check.registerPassableStruct MojoGrimoire.Check.checkRegisterField
*Rule: register-passable structs.* Each field must satisfy the register
trait of its struct (`checkRegisterField`). For `TrivialRegisterPassable`
the field must have a declarable type used by value, such as $`\mathsf{Int}`,
$`\mathsf{Bool}`, a thin function type or a struct
declaring that trait. For `RegisterPassable` the field may also be a
struct declaring `RegisterPassable` (`registerPassableStruct`). A list or an
array satisfies neither trait. A mismatch is `traitConformance`.

A struct declaring `TrivialRegisterPassable` is destroyed trivially.
Declaring a destructor, `__deinit__` or its older name `__del__`, also
breaks this trait. It is reported after field name conflicts and before
the destructor's shape, the initializers and the field types. The field
requirements come later in the declaration (`resolveStruct`).
:::

:::readable MojoGrimoire.Check.registerOrigin
*Definition: parameters whose origins are rejected after name resolution.*
A `mut` or `var` parameter cannot supply an origin if its type is used
by value, including a thin function type, or its struct declares
`RegisterPassable`. The latter also
rules out a `read` parameter. A `read` of a type used by value already
failed at the parameter's name. A `ref` argument supplies its origin
even for these types.
:::

:::readable MojoGrimoire.Check.defaultOther MojoGrimoire.Check.suppliedComparison MojoGrimoire.Check.comparisonShape MojoGrimoire.Check.traitComparison MojoGrimoire.Check.checkComparable MojoGrimoire.Check.suppliedMethod
*Comparison signatures.* The receiver and the other operand are both
`read` parameters of the struct's type. The Boolean result may be
written as a return type or an `out` parameter. Neither spelling adds
an operand. A raising method with this shape cannot fulfill the
nonraising requirement. A `Comparable` struct without `__lt__` of that signature fails with
`traitConformance`. Source members are checked before this requirement,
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
borrowed forward iterator. The reverse method requires it at the call.
A consuming forward iterator needs only movable elements.
:::

```pins
MojoGrimoire.Check.suppliedComparison 15728484160488764019

MojoGrimoire.Check.comparisonShape 2858612248933839319

MojoGrimoire.Check.trivialTrait 1174533198639013700

MojoGrimoire.Check.checkTrivialDestructor 3518386227136889094

MojoGrimoire.Check.passedInRegisters 11356006267537604992

MojoGrimoire.Check.registerPassableStruct 16039596985247028897

MojoGrimoire.Check.checkRegisterField 8802096485865593477

MojoGrimoire.Check.registerOrigin 10397618615082451198

MojoGrimoire.Check.defaultOther 2999334733515590371

MojoGrimoire.Check.traitComparison 3807375739501248706

MojoGrimoire.Check.checkComparable 12306264500263872054

MojoGrimoire.Check.suppliedMethod 3724146163788718575

MojoGrimoire.Check.equalityEvents 17832085345208804906

MojoGrimoire.Check.searchEvents 9095770873042184837

MojoGrimoire.Check.derivedEqualities 12466257454500674639

MojoGrimoire.Check.iterationErrors 1809613192781758129
```
