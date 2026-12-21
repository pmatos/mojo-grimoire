import VersoManual
import MojoGrimoire.Parse.SubsetTyped
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.SubsetTyped` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Members and calls that the types find: readable blocks" =>

:::moduleDocs
:::

Which members and calls are outside the subset depends on types.
The exclusions cover compile-time members, certain members of lists
and arrays and slices not yet specified. Each statement
is inferred from the types of the variables declared before it.
Inference gives the type of a member's receiver and the method
that an operator, a subscript, a test, a call of a value, a
construction or $`p \mathrel{+}= e` calls.

:::readable MojoGrimoire.Parse.unmodelledListMembers
*Definition: unavailable list members.* The members of `List` whose
types are not specified yet are those listed: methods that take or give
an optional value, a hasher, a writer, a pointer, an
allocation or a closure, and private members that use these types.
The length field, growth, annotations and storage teardown are defined.
A name that `List` lacks is no such member, and stays an unknown
attribute.
:::

:::readable MojoGrimoire.Parse.compileTimeMember
*Definition: compile-time members.* The flags
`__unsafe_is_trivially_movable`, `__unsafe_is_trivially_copyable` and
`__unsafe_is_trivially_deinitable` say whether moving, copying or destroying
a value is trivial. A String has all three flags. Lists and arrays have all three flags and the types `T`,
`IteratorType` and `IteratorOwnedType`. An `Int` and a `Bool` have all
three flags, `MIN`, `MAX` and `ConversionToPythonErrorType`. An
`Int` also has `MIN_FINITE`, `MAX_FINITE`, `dtype`, `DTYPE`, `length`,
`device_type`, `ParamListType`, `static_value`, `is_static_value`,
`is_tuple` and `is_value`. A range has all three flags, `Element`,
`IteratorType`, `ReversedType` and `dtype`. A strided range also
has `forward`. A struct has the move and destruction flags. It
has the copy flag when it supports copying. A field or method that
the struct declares keeps its own meaning, even one whose name
matches a compile-time member.
:::

:::readable MojoGrimoire.Parse.TypedScope MojoGrimoire.Parse.TypedScope.memberOutside (pin := MojoGrimoire.Parse.rangeMemberOutside)
*Excluded members.* A compile-time member of any value is outside
the subset, whether read, assigned or called. So are the listed
members of a list, an array or a range, and the members of a String
or of a quoted literal that are not specified yet, such as `find` or
`strip`, when called, or when they are not methods, such as
`ASCII_LETTERS`. Such a method named without a call is rejected. A bare `__init__` or `__deinit__` on a list
is outside the subset except as the target of an assignment.
A list’s `byte_length` is defined when called on a list whose element type
has a layout. Only then does the name carry the element size
(`sizedMethodName`). Other uses of this name on a list are outside the subset.
The inferred receiver type tells them apart from a struct's own field
or method of the same name. When inference gives no receiver type,
the member stays in the subset. A struct's static method called through
a value, `x.m(…)`, is outside the subset: Mojo evaluates `x` and then
calls the method without it.
:::

:::readable MojoGrimoire.Parse.sliceBoundFits MojoGrimoire.Parse.TypedScope.sliceOutside MojoGrimoire.Parse.refBindingOutside (pin := MojoGrimoire.Parse.TyEnv.collectionIndex) (pin := MojoGrimoire.Check.resolveMethodArgs) (pin := MojoGrimoire.Parse.collectionApplication) (pin := MojoGrimoire.Parse.primary) (pin := MojoGrimoire.Parse.TyEnv.collectionUse)
*Definition: slices outside the subset.* A slice of a list with no step,
or with a step of type `None`, gives a view into the list, a `Span`, and
is outside the subset when its parts fit: each is no list literal, and its
type is $`\mathsf{Int}` or `None`, or is not known. When a part does not
fit, the program is checked, and rejected. A slice of an array with no
step is outside the subset, and so is a slice of a user-defined struct
that declares `__getitem__`. A $`\mathsf{Bool}`, a struct with no getter
and an undeclared variable have errors of their own. Slicing a range
gives `typeMismatch`, even in a reference binding. String slices
also have their own diagnostics. A contiguous slice needs an explicit
unit and a strided slice fits no getter. Slices of other values lie
outside the subset. So does a `ref` bound to a strided
list slice.
If `var List` binds a range, the brackets in `List[i]()` and in an
annotation such as `List[Int]` denote a subscript. Its index is checked.
:::

:::readable MojoGrimoire.Parse.TypedScope.assigned
*Assigning to a method.* In the target of an assignment to the
initializer or destructor of a list, or to a method of a range,
the receiver alone is examined for constructs outside the subset.
The assignment gives `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.Place.typedOutside MojoGrimoire.Parse.Expr.typedOutside MojoGrimoire.Parse.Expr.listTypedOutside MojoGrimoire.Parse.outsideOperatorWrite MojoGrimoire.Parse.inOperatorResult MojoGrimoire.Parse.writeOutside MojoGrimoire.Parse.Stmt.ownTypedOutside (pin := MojoGrimoire.Parse.TyEnv.rangeArgOutside) (pin := MojoGrimoire.Parse.TyEnv.rangeAnnotation)
*Definition: in an expression and a statement.* The first such construct
in an inferred expression is found in the order of its text: in a field
of a place, a subscript of a struct, whose getter it calls, a call, a
method, a slice, and the operands and elements within. A member of a
quoted literal is that of its literal type. A statement's own
expressions are walked, the target of an assignment included, but not
the blocks it holds. A target is
walked as `assigned` says. A write, augmented or not, to a field or an
element of an operator's result lies outside the subset
(`inOperatorResult`). Each argument is examined with its parameter
before the next one. Calling a compile-time flag on a String
also lies outside the subset.
When $`e` gives a range and the annotation names the overloaded
function, `var r: range = e` and passing $`e` to a parameter annotated
with `range` lie outside the subset. A variable, parameter,
struct or function named `range` hides the standard library's name.
An access on a copied range, such as `r.copy().end` or `iter(r).curr`,
has a call as its receiver even when the copy has been given a temporary name.
:::

:::readable MojoGrimoire.Parse.invalidRangeResult MojoGrimoire.Parse.TypedExclusion MojoGrimoire.Parse.foundTyped MojoGrimoire.Parse.Stmt.typedOutside MojoGrimoire.Parse.Stmt.blockTypedOutside (pin := MojoGrimoire.Parse.TyEnv.rangeResult) (pin := MojoGrimoire.Parse.TyEnv.methodResult) (pin := MojoGrimoire.Parse.TyEnv.iterationType) (pin := MojoGrimoire.Parse.TyEnv.indexResult) (pin := MojoGrimoire.Parse.TyEnv.rangeRead) (pin := MojoGrimoire.Parse.inferExpr)
*Definition: in a block.* The statements are walked in the order of the
file, each before the statements it holds, and numbered as for the other
constructs. Each is inferred with the types in scope before it, which it
may extend. The condition of an `if` or a `while` is inferred as a
condition. In a `for`, the iterable must give a list, a list iterator or a range, stored or
given by an expression. Its type is inferred before the counter
enters scope with the iterable's element type. The header and its declaration
share a source line. An excluded header comes before other constructs
in the iterable or body. A call used as a receiver is examined at
its position in the statement.
A range constructor, iterator function or method called with the
wrong number of arguments supplies no receiver for an excluded member.
Its own error remains, even through an alias, a copy, a subscript
or an iterator call with further arguments. A subscript on a range
named `List` or `Array` that has the form of a collection type also
keeps its own error. In `for i in List[Int]():`, the index fails before the call
or the loop. An ordinary value subscript gives the range's element
type here. In `for i in List[True]:`, the header is therefore
excluded before checking the Boolean index.
:::

:::readable MojoGrimoire.Parse.Declared.typedOutside MojoGrimoire.Parse.typedOutsideSubset
*Definition: in a program.* Each function, method, initializer and
destructor is walked as inference reads it, with its builtin type names
bound, the types a variable hides marked, `Self` resolved, and each
shadowing variable under its own name. The methods that traits give and
comparison defaults are available when inferring calls. The walk starts from the
parameters and reports the first construct at the line of its statement.
:::

:::readable MojoGrimoire.Parse.returnsValue MojoGrimoire.Parse.outsideValueCall MojoGrimoire.Parse.TypedScope.boundValue MojoGrimoire.Parse.TypedScope.methodOutside (pin := MojoGrimoire.Parse.inferStmt) (pin := MojoGrimoire.Parse.Stmt.blockTypedOutside) (pin := MojoGrimoire.Parse.inferSimpleStmt)
*Rule: a field of a call that gives a value.* A call that returns a
reference can supply the receiver of a field, element or method access.
A successful `List.index` search also supplies fresh storage, so its
result can serve as a receiver. Otherwise an access on a call that
returns a value, including `len`, `range`, `iter` or `next`, is outside the subset.
The same rule applies to calls through function values. For a chain of
methods each result supplies the receiver type for the next method.
A call that does not resolve, such as one with the wrong number of
arguments or of a method that the receiver lacks, is rejected. The rule applies
to a call used as a place, whatever names a program declares.
:::

```pins
MojoGrimoire.Parse.TyEnv.iterationType 8326001734703000882

MojoGrimoire.Parse.TyEnv.rangeResult 15613520639727838386

MojoGrimoire.Parse.TyEnv.methodResult 15936529636553561218

MojoGrimoire.Parse.TyEnv.collectionIndex 496757323201199850

MojoGrimoire.Parse.TyEnv.rangeAnnotation 15162599814907718078

MojoGrimoire.Parse.TyEnv.rangeArgOutside 16119884548179087900

MojoGrimoire.Parse.rangeMemberOutside 11866424189011891957

MojoGrimoire.Parse.inferStmt 14011551156720261602

MojoGrimoire.Parse.TypedExclusion 15640661830058350060

MojoGrimoire.Parse.invalidRangeResult 18042800033029761091

MojoGrimoire.Parse.typedOutsideSubset 1203172195759179477

MojoGrimoire.Parse.Declared.typedOutside 2294072401338696727

MojoGrimoire.Parse.Stmt.blockTypedOutside 14181525478640015967

MojoGrimoire.Parse.Stmt.typedOutside 3468692899283773335

MojoGrimoire.Parse.foundTyped 5648563845792448933

MojoGrimoire.Parse.Stmt.ownTypedOutside 12940019308910626685

MojoGrimoire.Parse.Expr.listTypedOutside 15681191444427020491

MojoGrimoire.Parse.Expr.typedOutside 2583195418783260713

MojoGrimoire.Parse.Place.typedOutside 13148278245158873581

MojoGrimoire.Parse.TypedScope.memberOutside 17548755267714013698

MojoGrimoire.Parse.TypedScope 9703588380887879933

MojoGrimoire.Parse.compileTimeMember 7439707908744760719

MojoGrimoire.Parse.unmodelledListMembers 16680295901589226748

MojoGrimoire.Parse.TypedScope.assigned 7901157628215696754

MojoGrimoire.Parse.sliceBoundFits 15079204702448156853

MojoGrimoire.Parse.TypedScope.sliceOutside 3728593815288704801

MojoGrimoire.Parse.refBindingOutside 17385129380937550269

MojoGrimoire.Parse.returnsValue 17990649279695124798

MojoGrimoire.Parse.TypedScope.boundValue 7048415475732297049

MojoGrimoire.Check.resolveMethodArgs 330174319530433374

MojoGrimoire.Parse.TyEnv.indexResult 17136901017830781625

MojoGrimoire.Parse.outsideValueCall 16140336875826237791

MojoGrimoire.Parse.TypedScope.methodOutside 175748969488314207

MojoGrimoire.Parse.collectionApplication 9032840124276450570

MojoGrimoire.Parse.primary 15766881363091155278

MojoGrimoire.Parse.TyEnv.collectionUse 5035025817641047532

MojoGrimoire.Parse.TyEnv.rangeRead 75836045243639530

MojoGrimoire.Parse.inferExpr 10272999142768551954

MojoGrimoire.Parse.inferSimpleStmt 16672760856702178596

MojoGrimoire.Parse.outsideOperatorWrite 15837692173173851063

MojoGrimoire.Parse.inOperatorResult 2735956173823114291

MojoGrimoire.Parse.writeOutside 2565729493743626847
```
