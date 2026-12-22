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

:::readable MojoGrimoire.Parse.TypedScope MojoGrimoire.Parse.TypedScope.memberOutside (pin := MojoGrimoire.Parse.rangeMemberOutside)
*Excluded members.* A compile-time member of any value is outside
the subset, whether read, assigned or called. So are the listed
members of a list, an array or a range, and the members of a String
or of a quoted literal that are not specified yet, such as `find` or
`strip`, when called, or when they are not methods, such as
`ASCII_LETTERS`. Such a method named without a call is rejected. The listed members of a
number are outside the subset in any use (`unmodelledNumberMembers`). A bare `__init__` or `__deinit__` on a list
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
(`inOperatorResult`), and so does a transfer out of a member of a value
that a call returns (`TyEnv.valueRooted`). Each argument is examined with its parameter
before the next one. Calling a compile-time flag on a String
also lies outside the subset, and so does a call of a number type with
several values (`numberCallOutside`).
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
condition. In a `for`, the iterable must give a list, an array, a list iterator or a range, stored or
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

:::readable MojoGrimoire.Parse.outsideBuiltinValue MojoGrimoire.Parse.TypedScope.boundValue MojoGrimoire.Parse.TyEnv.valueRooted MojoGrimoire.Parse.outsideValueLoop MojoGrimoire.Parse.outsideValueTransfer MojoGrimoire.Parse.TypedScope.methodOutside (pin := MojoGrimoire.Parse.inferStmt) (pin := MojoGrimoire.Parse.Stmt.blockTypedOutside) (pin := MojoGrimoire.Parse.inferSimpleStmt)
*Rule: a field of a call that gives a value.* A field, element or method
can be taken from what any call gives. A call that returns a reference
gives a place. A call that returns a value, a construction, an operator or
a copy gives a value, held in a temporary whose members are places. A
successful `List.index` search supplies fresh storage too. Three accesses
on a value stay outside the subset: one on what `len`, `range`, `iter`,
`next` or a function value gives, or on a copy of a range; a `for ref`
loop over a member of a value; and a transfer `^` out of a member of a
value. A string literal is a value of its own and none of these. For
a chain of methods each result supplies the receiver type for the next
method. A call that does not resolve, such as one with the wrong number of
arguments or of a method that the receiver lacks, is rejected. The rule
applies to a call used as a place, whatever names a program declares.
:::

```pins
MojoGrimoire.Parse.outsideValueTransfer 7102121154704917826

MojoGrimoire.Parse.outsideValueLoop 9189926254518823423

MojoGrimoire.Parse.TyEnv.valueRooted 9341719158559929779

MojoGrimoire.Parse.outsideBuiltinValue 10254208960768115515

MojoGrimoire.Parse.TyEnv.iterationType 17888152909970500002

MojoGrimoire.Parse.TyEnv.rangeResult 15613520639727838386

MojoGrimoire.Parse.TyEnv.methodResult 15936529636553561218

MojoGrimoire.Parse.TyEnv.collectionIndex 4535938125501847587

MojoGrimoire.Parse.TyEnv.rangeAnnotation 15162599814907718078

MojoGrimoire.Parse.TyEnv.rangeArgOutside 17753911304516521385

MojoGrimoire.Parse.rangeMemberOutside 11866424189011891957

MojoGrimoire.Parse.inferStmt 14011551156720261602

MojoGrimoire.Parse.TypedExclusion 15640661830058350060

MojoGrimoire.Parse.invalidRangeResult 18042800033029761091

MojoGrimoire.Parse.typedOutsideSubset 12380484450357298697

MojoGrimoire.Parse.Declared.typedOutside 8113637835146770328

MojoGrimoire.Parse.Stmt.blockTypedOutside 12676648154351022523

MojoGrimoire.Parse.Stmt.typedOutside 3468692899283773335

MojoGrimoire.Parse.foundTyped 5648563845792448933

MojoGrimoire.Parse.Stmt.ownTypedOutside 7911437823702412723

MojoGrimoire.Parse.Expr.listTypedOutside 15681191444427020491

MojoGrimoire.Parse.Expr.typedOutside 12345807401012428380

MojoGrimoire.Parse.Place.typedOutside 5891792217736778597

MojoGrimoire.Parse.TypedScope.memberOutside 8970389689298960530

MojoGrimoire.Parse.TypedScope 9703588380887879933

MojoGrimoire.Parse.TypedScope.assigned 16710534946488827133

MojoGrimoire.Parse.sliceBoundFits 3346737952013264740

MojoGrimoire.Parse.TypedScope.sliceOutside 4528741579563047904

MojoGrimoire.Parse.refBindingOutside 11047147489091247033


MojoGrimoire.Parse.TypedScope.boundValue 16816727510331361418

MojoGrimoire.Check.resolveMethodArgs 6118713600593402581

MojoGrimoire.Parse.TyEnv.indexResult 17136901017830781625


MojoGrimoire.Parse.TypedScope.methodOutside 5685180833455733639

MojoGrimoire.Parse.collectionApplication 16415752793452872058

MojoGrimoire.Parse.primary 4830807247860745411

MojoGrimoire.Parse.TyEnv.collectionUse 8255113053562884967

MojoGrimoire.Parse.TyEnv.rangeRead 16963004450323990044

MojoGrimoire.Parse.inferExpr 27935350486262957

MojoGrimoire.Parse.inferSimpleStmt 3546390662150656784

MojoGrimoire.Parse.outsideOperatorWrite 15837692173173851063

MojoGrimoire.Parse.inOperatorResult 18000618306425068110

MojoGrimoire.Parse.writeOutside 2565729493743626847
```
