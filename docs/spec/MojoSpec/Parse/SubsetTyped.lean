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
and arrays, slices not yet specified, and calls that may raise in functions that cannot. Each statement
is inferred from the types of the variables declared before it.
Inference gives the type of a member's receiver and the method
that an operator, a subscript, a test, a call of a value, a
construction or $`p \mathrel{+}= e` calls.

:::readable MojoGrimoire.Parse.unmodelledListMembers MojoGrimoire.Parse.raisingNames
*Definition: the members and the functions.* The members of `List` whose
types are not specified yet are those listed: methods that take or give
an optional value, an iterator, a hasher, a writer, a pointer, an
allocation or a closure, or that raise, and the private methods, fields
and parameters of the list.
A name that `List` lacks is no such member, and stays an unknown
attribute. The functions that may raise are those that declare `raises`,
each named with its struct when it is a method, and the $`k`-th
declaration of an overloaded name by the name of that overload.
For a method, the selected declaration after comparison defaults are
supplied determines whether the call may raise. A default is nonraising
even when another overload of the same name can raise.
:::

:::readable MojoGrimoire.Parse.compileTimeMember
*Definition: compile-time members.* The flags
`__unsafe_is_trivially_movable`, `__unsafe_is_trivially_copyable` and
`__unsafe_is_trivially_deinitable` say whether moving, copying or destroying
a value is trivial. Lists and arrays have all three flags and the types `T`,
`IteratorType` and `IteratorOwnedType`. An `Int` and a `Bool` have all
three flags, `MIN`, `MAX` and `ConversionToPythonErrorType`. An
`Int` also has `MIN_FINITE`, `MAX_FINITE`, `dtype`, `DTYPE`, `length`,
`device_type`, `ParamListType`, `static_value`, `is_static_value`,
`is_tuple` and `is_value`. A struct has the move and destruction flags. It
has the copy flag when it supports copying. A field or method that
the struct declares keeps its own meaning, even one whose name
matches a compile-time member.
:::

:::readable MojoGrimoire.Parse.TypedScope MojoGrimoire.Parse.TypedScope.raisingOf MojoGrimoire.Parse.TypedScope.raisingCall MojoGrimoire.Parse.TypedScope.memberOutside
*Definition: a call that may raise, and a member.* In a body that does
not raise, a call of a function or a method that declares `raises` is
outside the subset; of an overloaded name, only a call that resolves to
an overload that declares `raises` is. A call of a struct's name calls
its initializer, which wins over a function of that name. A variable in
scope hides a function.
For a call through a value, the value’s function type determines whether
the call may raise. Taking the value alone makes no call. A compile-time member of any value is outside
the subset, whether read, assigned or called. So are the listed
members of a list or an array. A bare `__init__` or `__deinit__` on a list
is outside the subset except as the target of an assignment.
A list’s `byte_length` is defined when called on a list whose element type
has a layout. Only then does the name carry the element size
(`sizedMethodName`). Other uses of this name on a list are outside the subset.
The inferred receiver type tells them apart from a struct's own field
or method of the same name. When inference gives no receiver type,
the member stays in the subset. A method of a struct called on its
receiver may raise.
:::

:::readable MojoGrimoire.Parse.sliceBoundFits MojoGrimoire.Parse.TypedScope.sliceOutside MojoGrimoire.Parse.refSliceOutside
*Definition: slices outside the subset.* A slice of a list with no step,
or with a step of type `None`, gives a view into the list, a `Span`, and
is outside the subset when its parts fit: each is no list literal, and its
type is $`\mathsf{Int}` or `None`, or is not known. When a part does not
fit, the program is checked, and rejected. A slice of an array with no
step is outside the subset, and so is a slice of a struct that has a
`__getitem__`, or of any other value but a $`\mathsf{Bool}`, a struct
with no getter and a variable that is not declared, which have errors of
their own. A `ref` bound to a strided slice is outside the subset.
:::

:::readable MojoGrimoire.Parse.TypedScope.rangeOutside MojoGrimoire.Parse.TypedScope.assigned
*Definition: an explicit initializer.* A call of `range` as the argument
of $`p.\mathtt{\_\_init\_\_}`, where $`p` is no list, is outside the
subset. In the target of an assignment,
$`q.\mathtt{\_\_init\_\_}` and $`q.\mathtt{\_\_deinit\_\_}` of a list
$`q` stand for $`q`.
:::

:::readable MojoGrimoire.Parse.Place.typedOutside MojoGrimoire.Parse.Expr.typedOutside MojoGrimoire.Parse.Expr.listTypedOutside MojoGrimoire.Parse.Stmt.ownTypedOutside
*Definition: in an expression and a statement.* The first such construct
in an inferred expression is found in the order of its text: in a field
of a place, a subscript of a struct, whose getter it calls, a call, a
method, a slice, and the operands and elements within. A statement's own
expressions are walked, the target of an assignment included, but not
the blocks it holds. A target is
walked as `assigned` says, and a method's arguments as `rangeOutside`
says too.
:::

:::readable MojoGrimoire.Parse.foundTyped MojoGrimoire.Parse.Stmt.typedOutside MojoGrimoire.Parse.Stmt.blockTypedOutside
*Definition: in a block.* The statements are walked in the order of the
file, each before the statements it holds, and numbered as for the other
constructs. Each is inferred with the types in scope before it, which it
may extend. The condition of an `if` or a `while` is inferred as a
condition. In a `for`, the iterable is inferred before the counter
enters scope with the range's element type. The header and its declaration
share a source line. Each block is walked statement by statement.
:::

:::readable MojoGrimoire.Parse.Declared.typedOutside MojoGrimoire.Parse.typedOutsideSubset
*Definition: in a program.* Each function, method, initializer and
destructor is walked as inference reads it, with its builtin type names
bound, the types a variable hides marked, `Self` resolved, and each
shadowing variable under its own name. Comparison defaults are available
when inferring calls. The walk starts from the
parameters and reports the first construct at the line of its statement.
:::

:::readable MojoGrimoire.Parse.returnsValue MojoGrimoire.Parse.TypedScope.boundValue
*Rule: a field of a call that gives a value.* A field, an element or a
method is read only from a call that returns a reference. One of a call
that returns a value, `len` included, is outside the subset. A call that
does not resolve, such as one with the wrong number of arguments or of a
method that the receiver lacks, is rejected. This rule applies to the
bindings created for these calls. A user binding keeps its usual meaning
even when its name starts with `__call_ref`.
:::

```pins
MojoGrimoire.Parse.typedOutsideSubset 16609562630005531381

MojoGrimoire.Parse.Declared.typedOutside 8534635164515822275

MojoGrimoire.Parse.Stmt.blockTypedOutside 16060889229204227059

MojoGrimoire.Parse.Stmt.typedOutside 11694513811408154201

MojoGrimoire.Parse.foundTyped 10777154662167271852

MojoGrimoire.Parse.Stmt.ownTypedOutside 14278260618862671322

MojoGrimoire.Parse.Expr.listTypedOutside 12749647019827677862

MojoGrimoire.Parse.Expr.typedOutside 4406468214144178163

MojoGrimoire.Parse.Place.typedOutside 15852121509847417836

MojoGrimoire.Parse.TypedScope.memberOutside 10280187629235526712

MojoGrimoire.Parse.TypedScope.raisingCall 9313784494255414037

MojoGrimoire.Parse.TypedScope.raisingOf 4142943233518399483

MojoGrimoire.Parse.TypedScope 391091058422182854

MojoGrimoire.Parse.compileTimeMember 9957081197577551086

MojoGrimoire.Parse.raisingNames 3794981538030070965

MojoGrimoire.Parse.unmodelledListMembers 14163299195041304678

MojoGrimoire.Parse.TypedScope.rangeOutside 8072180992221598011

MojoGrimoire.Parse.TypedScope.assigned 11228746790646011296

MojoGrimoire.Parse.sliceBoundFits 8749458897152149729

MojoGrimoire.Parse.TypedScope.sliceOutside 4386562687334211615

MojoGrimoire.Parse.refSliceOutside 5288758122599903746

MojoGrimoire.Parse.returnsValue 17990649279695124798

MojoGrimoire.Parse.TypedScope.boundValue 4342552644511960082
```
