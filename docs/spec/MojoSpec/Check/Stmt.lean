import VersoManual
import MojoGrimoire.Check.Stmt
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Stmt`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Statements: readable blocks" =>

:::moduleDocs
:::

The checking of statements. `MojoGrimoire.Check.Block` checks the blocks
themselves, and `MojoGrimoire.Check.Exit` says where variables end, how
the branches of an `if` join and what a loop's body must leave.

A block is a scope: the variables it declares end with it. A declaration
may not reuse the name of a variable in scope, so no variable hides
another, though sibling blocks may reuse a name; a declaration that
shadows a variable of an enclosing block has a name of its own by then
(`unshadow`); a variable named `print`
hides it, and printing is then a call of the variable; inference
makes it a call of the method when its struct type declares `__call__`. With no variable of that name in scope, inference makes it a call
of the program's own struct or function named `print`, which this checks
as any other call. When inference could not
find a declaration's type, validation checks its initializer before it
rejects the declaration, so that the initializer's own error is reported,
as Mojo does. A declared type in which a variable hides a
name is `valueAsType`, before any other error of the declaration.

Assigning to a part destroys its old value, so the same holds for the
part as for a variable that ends (`cannotEnd`), and a part moved out may
not be assigned whole while it still holds a refilled field. Assigning
through a reference, or to an element, needs the old value initialized,
with no field moved out.

Returning a variable copies it implicitly, as any other returned place is
copied, so its type must be implicitly copyable; `return x^` moves it. A literal with no list or array expected
that initializes a declared variable, a place assigned to or a function's
result fits no initializer of its type, nor, where an `Int` is
expected, does one of any length but 1. A function that returns a reference
returns a location within its own origin, as `withinOrigin` decides.

A function that returns nothing may return a value of type `None`, such as
`return f()` of a function `f` that returns nothing: Mojo converts
the value to `None`, and any other type is `typeMismatch`, after the
value's own errors. A bare `return` gives `None`, which a function whose
result is not `None` converts to its result type, so that is
`typeMismatch` too. A list literal fits no initializer of `None`,
as for a declared variable (`checkInitValue`). A value returned from an
`__init__` initializes its `self`: Mojo converts it to the struct's own
type, so another type is `typeMismatch`, a literal that no initializer
takes is `noMatchingInit`, and the old `self` must be allowed to end.

An assignment to a name of a declaration that no variable in scope hides
is `immutablePlace` before anything else of it: a name of the standard
library's prelude, `len = 5` or `len += 1`, a struct of the program,
`P = 5`, or a function of it, `f = 5`. `None` and
`__is_run_in_comptime_interpreter` report first a name of the value that
names nothing in scope, so `None = zz` is `unknownVariable`, but
`None += zz` is `immutablePlace` (`rejectDeclaration`). So is an assignment to a subscript of a prelude
name, `len[0] = 5`, once each index expression's own error is reported and
before the index's misfit, and a subscript of a prelude value with no
subscript, `None[0] = 5`, is `notAList` before its indices
(`rejectSubscriptTarget`).

An assignment changes its place as a whole. Into a subscript of a struct
that declares `__setitem__` but not `__getitem__`, it is `missingMethod`,
before any error of the place but its receiver's. It checks the
indices of its place before its value, as Mojo does, so the value
sees what an index moves out or changes; an index's error of a later
pass than typing comes in that pass's phase, after the value's errors of
earlier passes. That the place may be changed is checked once its
indices are typed, before the value, as Mojo does. Into the
element of an `Int`,
it locates the `Int` before it evaluates the value, as `__setitem__` takes
it as `self`, so the value may not invalidate that location, and reads
the index, an argument of `__setitem__`, once the value is evaluated, so
the value may not invalidate a place the index is read from. The
rule for statements below covers augmented assignments.

A loop whose body can reach
its end and leaves a part moved out, a part that may hold a value, a
touched part, a piece or an invalidated reference that the state before
the loop lacks is checked once more from the state before it with those
added, since the next iteration starts so; the state after the loop has
them too. The changes recorded for operands start afresh with each
statement.

:::readable MojoGrimoire.Check.checkDeclInput MojoGrimoire.Check.checkDecl MojoGrimoire.Check.checkDiscardDecl MojoGrimoire.Check.checkAssign MojoGrimoire.Check.listUnknown MojoGrimoire.Check.checkSimple (pin := MojoGrimoire.Check.cannotEndPart) (pin := MojoGrimoire.Check.touchedAfterMove) (pin := MojoGrimoire.Check.rangeIndexBase) (pin := MojoGrimoire.Check.checkConstructed)
*Rule: statements.* Assigning to a member that is no field, such as `xs.index` or `x.MAX`, gives
`immutablePlace` once the indices in the receiver have been checked.
An element that is assigned is located after its index is evaluated, so the index may be a call that
changes the list, as in `a[h(a)] = 5`.
A loop target that is a part of a value just made, as in `for f().x in xs`, is `immutablePlace`.
A statement that holds no block is checked so; an
`if` and a loop are checked by the rule of blocks, in the next section.
A range subscript follows the rule for computed values (`rangeIndexBase`).
A struct that is to die with only some of its fields is `partiallyDestroyed` where the program can get there (`partlyCall`).

* $`\mathsf{var}~x : t~(= e)^?` needs a $`t` in which no variable hides
  a name and that names no struct the program does not declare, before
  anything else (`rejectTypeName`), a $`t` a variable may have
  (`declarableTy`) and an $`e`
  of type $`t`, by `checkInitValue`, as do an assignment and `return`, and declares $`x`, initialized when $`e` is given; $`x`
  may not be the name of a variable in scope, so no variable hides another.
  When it is, the own expression of $`e` is typed first (`valueOwn`), as Mojo does: a literal in full, against
  $`t` (`checkInitValue`) when $`t` is declared, a call by reference,
  and anything else as an argument's own expression. Any other conversion
  to $`t` comes after the duplicate name, and so does the error of a method named
  without a call, which is one only once a variable keeps it: after `var f = 1`,
  `var f = s.upper` is `duplicate` and `var f = max` is `ambiguousCall`. When inference left $`t` as $`?`, $`e` is checked first, so
  that its own error, such as an unknown field, is reported, as Mojo does.
  A struct with an origin parameter that neither $`t` nor $`e` gives is
  `noMatchingInit`;
  a list in $`t` whose element type leaves an origin open is a `typeMismatch` (`openElements`);
  When $`t` holds a pointer, the declaration uses every place that the
  origin in $`t` names (`requireTargets`): after `a` has been moved,
  `var p: Pointer[T, origin_of(a, h.x)] = Pointer(to=h.x)` is rejected.
  A pointer in a temporary that no program names may have a type that no
  program can write;
  When $`t` is the type of the name of a type or of a module, the declaration is
  `typeAsValue` before anything else.
  A constant of a type of functions with a `ref` parameter follows its own rule (`checkConstantFunction`);
* The implicit declaration at the start of each `for` iteration
  binds a range counter or an element taken from a consumed list with
  `iteration` access. A value that a case takes out of a `union` or an
  `Optional` is a variable like any other. A borrowed traversal binds an immutable reference.
  Moving a stored borrowed iterator into another variable ends the
  old binding but keeps the same list as the new binding's origin.
  Assignment can replace the snapshot only with one of the same direction
  and origin. It leaves the source itself unchanged.
  This name is already in scope for the first written statement, so
  declaring it again in that block gives `duplicate`.
* $`\_ : t~(= e)^?`, the typed discard (`checkDiscardDecl`), declares
  nothing: it needs the same $`t`, and an $`e` of type $`t` checked by
  reference, as $`\_ = e` is, with no duplicate name to report; without
  $`e` it does nothing, and $`\mathsf{var}~\_` alone is
  $`\mathsf{unknownVariable}`;
* $`\mathsf{ref}~x = e` binds $`x` to a reference, as the next section
  says. A binding through a consumed temporary retains its uninitialized
  origin. The name $`x` may not hide a variable in scope either, and the own
  expression of $`e` is typed before that is reported (`valueOwn`). A
  $`\mathsf{ref}` in a pattern, as in $`\mathsf{ref}~a, b = t`, gives
  references that only read, even when $`t` may change (`patternPart`);
* $`x = e`, and $`x \mathrel{op}= e`, which inference reads so, where
  $`x` is a struct or a function of the program, or a name of the
  standard library's prelude that the program does not hide, and no
  variable in scope has that name, is $`\mathsf{immutablePlace}` before
  anything else, its value included: Mojo finds the declaration, which may
  not change. For `None` and `__is_run_in_comptime_interpreter`, a name
  that an $`e` other than $`x \mathrel{op} e'` reads and that names
  nothing in scope comes first (`rejectDeclaration`).
  A subscript of a prelude name, such as $`\mathsf{len}[0] = e`, is the
  same once its index expressions' own errors are reported, and one of a
  prelude value with no subscript is $`\mathsf{notAList}` before them
  (`rejectSubscriptTarget`);
* $`p = e` (`checkAssign`) where $`p` holds a subscript of a struct that has a setter
  and no getter is $`\mathsf{missingMethod}`, before anything else
  but the errors of the subscript's receiver (`rejectSetterOnly`);
  on a subscript of a struct that has a getter and no setter it
  is checked through the getter (`assignGetter`); else it checks
  the indices of $`p` first, as Mojo does, so that $`e` sees
  what they move out or change: a subscript of an array in $`p` thus
  invalidates a reference into an element of a list that the array holds,
  which $`e` reads, and the assignment is
  $`\mathsf{invalidatedReference}`. It then types $`p` in full, its fields
  and its subscripts, before $`e`, as Mojo does, unless $`p` goes through a struct's getter (`throughGetter`). It
  then needs a place the function may change, and checks $`e`.
  Where $`p` is a name that nothing declares, the errors of $`e` come before it
  (`checkAlone`), unless the assignment is an augmented one.
  A value that is a literal with no element type or an
  $`\mathsf{Int}` literal of the wrong length is checked as an initializer
  of $`p`'s type first (`listUnknown`, `wrongIntLiteral`); any other value is
  typed first. When $`e` is a call or a method call
  that would be copied implicitly, its type, read by reference, must first
  fit $`p`, or the assignment is a type mismatch, as Mojo reports
  it before the copy. It then needs $`p` of $`e`'s type. Building the
  result into $`p` must respect the location rules of `checkConstructed`.
  An error of a later pass than typing in an index comes in its own
  phase, after these. Where $`p` is an element of an $`\mathsf{Int}`, the
  places that its index reads must still be valid, but for those that the index
  or $`e` ends once it is done with them. $`p` is changed as a
  whole, its old value ends, and $`p` is initialized. The old value may
  not end, as at the end of a variable, with the parts of $`p` taken as
  the value's own, $`p` itself uninitialized when a part at or above it
  is. A part in $`M` may not be assigned whole while it holds a refill.
  Moving the part whole separates fields added later from any enclosing
  owner held whole earlier. If those fields are moved out again without
  being touched, the empty part may be assigned whole. Moving each field from a whole part
  still prevents that assignment. Assigning $`p` removes from $`M`, $`T` and
  $`P` the parts at or below $`p`, adds $`p` to $`H`, and adds to $`T`
  the part of $`H` above $`p`, if any. When a part above $`p` is
  uninitialized, the parts from it down to the part above $`p` become
  pieces. The `self` of `__init__` itself stops being a piece once its
  fields are all assigned, since it is then whole, unless it was moved out
  whole first. Assigning a part below a field in $`M` does not remove it.
  Through a reference or to an element, the old value is read first, so
  it must be initialized, and the reference not invalidated, but by a
  subscript of an array in $`e`, which Mojo makes after it
  locates the reference. Into the element of an $`\mathsf{Int}`, the
  $`\mathsf{Int}` is located before the value is evaluated, so a change
  the value makes may not invalidate it, and the index, an argument of
  `__setitem__`, is read once the value is evaluated, so the value may not
  invalidate a place it, or the index of an $`\mathsf{Int}` that holds
  the element, is read from (`intElemIndices`): `k[r][0] = low(ys)` is
  rejected when `low` invalidates `r`.
  $`p \mathbin{op}= e` is checked as $`p = p \mathbin{op} e`, with the
  indices of $`p` that run a call saved before, as *Destinations of
  writes* says.
* an expression statement checks its expression, once `checkSetter` has
  checked what a setter call needs. One that is a place, $`p\,\hat{}`
  included, is only typed and located (`locateReads`): it is neither
  copied nor moved, a bare variable or a field of one need not be
  initialized, an element reads the value it indexes and $`q\,\hat{}` the
  value it borrows, which must be there, and $`p\,\hat{}` also needs a value
  it could transfer. One that returns a reference through a
  reference bound to a temporary is $`\mathsf{notAPlace}`. Mojo accepts
  it, but its temporary would be destroyed twice, which is not yet
  specified;
* $`\_ = e` checks $`e` by reference (`checkExprAs` with `asRef`): a
  place, $`p\,\hat{}` included, which is checked as a transfer, and a
  call that returns a reference are neither copied nor moved;
* `print`, unless a variable in scope named `print` hides it, which
  `rejectCalledVar` rejects once the arguments are typed, checks
  its arguments as above, each argument's own expression typed before an
  argument that it cannot write is reported (`argOwn`, as a call's
  arguments before its misfit), then that its place arguments, and what its
  literal arguments read late, are still initialized and not invalidated;
* `return` gives a value of the result type, and a bare `return` gives
  $`\mathsf{None}`, which must be the result type too: a bare `return`
  where the result type is not $`\mathsf{None}`, and a value of another
  type where it is, are $`\mathsf{typeMismatch}`. It checks the state at a
  return and makes what follows unreachable.
  A list literal returned where the result type is $`\mathsf{None}` fits
  no initializer of it, and is
  $`\mathsf{noMatchingInit}` once its elements are typed, as for a
  declared variable. A value returned from an `__init__` initializes its
  `self`, of the struct's type, as the value of the assignment to `self`
  does (`checkAssign`): the struct's type takes the place of the result
  type, so a value of another type is $`\mathsf{typeMismatch}`, a literal
  that no initializer of the struct takes is $`\mathsf{noMatchingInit}`,
  and a place that is not implicitly copyable is
  $`\mathsf{implicitCopy}`. A function that returns a
  reference returns a location whose origins are all within its own
  origin, as the previous section says, and that points into no temporary (`tempOrigin`): it
  is $`\mathsf{escapingReference}` otherwise, a call whose origin
  argument is itself a temporary or is read late included, which locates
  no reference, once the returned value's type has been compared with the
  result's (`refReturn`). A value that is no location, such as a literal,
  `None`, an arithmetic result or a call that returns no reference, is
  checked as the value of the result type first, and is
  $`\mathsf{escapingReference}` then (`noneValue`, `valueReturn`), as is a
  bare `return` there, even with a result of type $`\mathsf{None}`;
* `drop p` requires all of $`p` to be initialized. A struct built by
  assigning all its fields may be destroyed here. A conditional
  drop also permits an empty slot. Each drop records its destructor call
  (`dropCall`), checks that the owned place may end, and marks it as
  moved (`checkDrop`). A strict drop through a reference bound with
  `ref` records the destructor call for an assignment in place.
  Before replacement or destruction, `checkPartEnd` checks whether a
  struct would end partly built.
That the old value may not end is a check of the flow phase's last
stage, `ends`, and so is that no way reaches the end of the block of a `guard`
(`guardFallsThrough`).
A standalone call that returns a reference
does not read or copy the result, also when a `var` origin names it. A discard of that result does read it,
and is rejected as `uninitializedUse`.
An assignment to a variable that holds a view follows the rule of views.
A variable declared with a pointer type that leaves its origin open needs a
value, and is `invalidType` without one. An assignment to a variable that holds
a pointer makes it valid again, and a pointer that does not convert gives the
error of the rule on such pointers. A reference bound to the target of a pointer
needs that target.
:::
```pins
MojoGrimoire.Check.cannotEndPart 16604848654402558483

MojoGrimoire.Check.touchedAfterMove 14094494737293033502

MojoGrimoire.Check.checkDeclInput 10503873860659122453

MojoGrimoire.Check.checkDecl 2415603321481088561

MojoGrimoire.Check.checkDiscardDecl 2275585146772029165

MojoGrimoire.Check.checkAssign 12548930610436239045

MojoGrimoire.Check.listUnknown 3263824602094149464

MojoGrimoire.Check.checkSimple 10865032695673313782

MojoGrimoire.Check.rangeIndexBase 9264944186971339563

MojoGrimoire.Check.checkConstructed 17858925873271702411
```
