import VersoManual
import MojoGrimoire.Check.Ref
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Ref`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "References: readable blocks" =>

:::moduleDocs
:::

The checking of references: what a `ref` binding or a returned reference may
point into, and whether it may be changed.

A value that gets its own storage in a binding, such as a String copy,
initializes a fresh variable. Otherwise `ref x = e` needs a located operand
(`MojoGrimoire.Check.locOf`): a place, or a call of a function or method
that returns a reference. Borrowed temporary arguments are left out.
A consumed temporary leaves an uninitialized origin. The other
origins are the places the reference may point into, namely the
place itself, or the origins of the arguments, a method's receiver
included, passed to the parameters that the callee's origin names. A
reference may be changed only when every origin may be. A use requires
the part it uses to be initialized in every origin. Binding or returning
a reference to a variable or field only locates it, even if its value
was moved away. After `var x: Int` and `ref r = x`, reading `r` is an
uninitialized use until `x` gets a value. If `x = 1` comes first, `r`
reads as `1`.

A function returns a reference within its own origin: each origin of the
returned reference is a parameter the origin names, or a part of one
through fields and elements of arrays, at any depth. An element of a
list has an origin of its own. A `read` parameter of type `Int` or `Bool` has
no memory origin, so an origin may not name one, which validation reports
when no other declaration's resolution may fail first.

:::readable MojoGrimoire.Check.checkRefCall MojoGrimoire.Check.checkRefCall_id MojoGrimoire.Check.locateResult MojoGrimoire.Check.returnsPart MojoGrimoire.Check.bindReference
Locating the result of a call requires the same receiver, arguments
and releases as borrowing it. Only the access to the result itself is
omitted. In `ref r = f([1])`, where `f` returns a reference through its
`var` parameter, the call consumes the list. Binding `r` is allowed.
Passing `f([1])` to a function that reads its argument would already
use the consumed list. A binding and a call used as a place both retain
the possible origins, their shapes, mutability and any temporary or
consumed storage. A reference bound to a call that returns one points to a
part of its origins that only the callee knows, so each of its shapes ends
in the step $`\ast_r` of that reference (see invalidation).
:::

:::readable MojoGrimoire.Check.stringNoOrigin (pin := MojoGrimoire.Check.refTarget) (pin := MojoGrimoire.Check.operandTy.argumentTy)
*Predicates and byte counts.* A String test or byte count has no
memory origin. Binding a reference to `s.byte_length()` therefore gives
`escapingReference`. A negation or a short-circuited test on a String
also gives a result without an origin. When both operands are Strings,
`and` or `or` gives a String with fresh storage instead. A failed
operation reports its own error first.
For instance, `ref t = s.__getitem__(0)` still requires a unit.
:::

:::readable MojoGrimoire.Check.rangeResult MojoGrimoire.Check.rangeResult.isRange (pin := MojoGrimoire.Check.refTarget)
*Temporary range values.* A new range, an indexed element and the
result of `len(r)` or `r.__len__()` on a range have no memory origin.
A `ref` binding to such a result gives `escapingReference` once the
arguments are typed. A range among extra arguments of the built-in
`len` still leaves the call's own error first.
:::

:::readable MojoGrimoire.Check.viewSteps MojoGrimoire.Check.elementSteps MojoGrimoire.Check.shownSteps MojoGrimoire.Check.argSteps MojoGrimoire.Check.viewShapes
*Definition: what a view shows.* A view of a list shows the elements of the
list, and one of an array the array itself, whose elements it holds in
place. A view of a view shows what that view shows. A view that a call gives
shows elements of a part of its origins that only the callee knows. So a
change of the length of a list ends each view of it, as it ends a reference
to an element.
The reference that a loop binds to an element of a list goes one step below the
list, so a pointer to the loop variable is a pointer to an element.
:::

:::readable MojoGrimoire.Check.registerValue MojoGrimoire.Check.locatePlace MojoGrimoire.Check.readOuterIndexBase MojoGrimoire.Check.refAccess MojoGrimoire.Check.refOfPlace MojoGrimoire.Check.noMemoryOrigin MojoGrimoire.Check.refTarget MojoGrimoire.Check.refLocated MojoGrimoire.Check.refReturn MojoGrimoire.Check.valueReturn (pin := MojoGrimoire.Check.structMisfit) (pin := MojoGrimoire.Check.checkIteration) (pin := MojoGrimoire.Check.rejectHiddenIndex) (pin := MojoGrimoire.Check.checkValueCall) (pin := MojoGrimoire.Core.calleeMethod) (pin := MojoGrimoire.Check.rejectHiddenBase)
*Rule: what a reference names.* $`\mathsf{ref}~x = e` needs $`e` to be a
place, which it locates: a bare or field place is not read, while a
subscript reads the container it indexes; or a call or a method call whose
signature returns a reference. A list's `capacity()`, `reserve(n)`, private
growth, annotation and teardown methods give results without a memory
origin. Binding such a result by reference gives
`escapingReference` once the call and its arguments have been checked.
Any other $`e` left bound by reference is a value: one of a
register-passable type has no memory origin, $`\mathsf{escapingReference}`
(`registerValue`), as is a conditional whose arms are values of such a
type, and any other gives no reference,
$`\mathsf{notAReference}`, but only after $`e` itself is checked whole: its own errors, of its callee,
its arguments and its indices, come first, as an error inside an
operand comes before the operation's. For example, `ref r = f(a)` where
no overload of `f` fits gives `noMatchingInit`; `ref r = nope(a)` gives
`unknownVariable`; and with `var xs: List[Int]`, `ref x = xs[0]()` gives
`missingMethod` for the `Int`'s `__call__`.
In `ref r = p^`, when `p^` is a borrowed
transfer, Mojo first types the place, including its indices. An element
or a reference binding gives `transferFromElement` even if the container
was moved. A `read` or `ref` parameter gives `transferFromBorrowed`.
Otherwise `p` must be whole. The binding leaves its value in place.
A place gives a reference to itself, or
to the origins of the reference it goes through, and may be changed when
its variable may be: through $`p\,\hat{}` too, as Mojo allows, but not
through an element of a place reached through $`p\,\hat{}`, such as
`p^.l[0]` or `l^.__getitem__(0)`, which Mojo passes to the
element's getter as a value that cannot be changed.
A part of a value that a call returns, `ref r = mkh(1).t`, may be changed
through the binding, though the value itself may not be changed where it
is made.
There is one more case. In `for i in range(…):`, both `ref x = i`
and `ref x = i^` give a mutable reference to this iteration's counter.
When a call takes two `ref` arguments, `(i, i)`, `(x, x)` and `(i, x)`
give immutable loans, which may overlap.
A call that returns a reference through a `ref` parameter passed `i`
still gives an immutable reference.
A call gives its origins as a located operand. A `return` names its
reference through the same located operand. A reference into a consumed
temporary cannot be returned. Like a call that locates no operand because
an argument is temporary or read late, it is $`\mathsf{escapingReference}` there
(`refReturn`), once the returned value's type has been compared with the
result's. A returned value that is no location, `None` where no variable
has that name (`noneValue`), or any expression but a place, $`p\,\hat{}`
and a call that returns a reference (`valueReturn`), has no memory
origin: it is checked against the result type, and is
$`\mathsf{escapingReference}` then. A call of a name that a variable in scope hides
is checked as a call, which rejects it when the variable's type has no
`__call__`. So is a call whose callee's signature fails to resolve
(`calleeResolution`), such as an operator method of a struct of the
wrong number of operands, by name or made by inference from an operator
such as $`1 + u` or $`-u`, which is $`\mathsf{arityMismatch}` before
the missing origin. So is a method call
whose receiver's type lacks the method, which reports
$`\mathsf{unknownAttribute}`, or $`\mathsf{missingMethod}` of `__call__`
for a call of a field, before the missing origin, and a method
call with another number of arguments than its signature takes, such as
$`xs.\mathtt{copy}(1)`, which reports its arguments' errors and then the
misfit. So is a call that two overloads fit equally well, which reports
its arguments' errors and then $`\mathsf{ambiguousCall}`. An `and`, `or`
or `not` is no call, but a `ref` binding of one whose operand fails so,
or is such an ambiguous call, reports that error first (`testMisfit`).
The signature of a call determines what it names even with destructions
around it. A release around the call keeps its location. A second release
around that operand takes the value first, which requires it to be live.
A place with destructions around it names nothing.
Any other expression, a struct's construction included, is rejected.
A function of the program used as a value lives in no memory, so a binding
of it is $`\mathsf{escapingReference}`, and so is a return of it, once
its type is compared with the result type.
A place through the element of an $`\mathsf{Int}` has no memory origin,
and is $`\mathsf{escapingReference}`, in a binding or a return alike,
once the place is typed, and in a return once its type is compared with
the result type, before any later error.
A binding needs a place with a memory origin, one that has storage of its
own. A place whose variable is a `read` parameter, or a method's `read
self`, of a type that Mojo uses by value has none: the value is a copy,
and so is each of its fields, at any depth. Such a binding is
$`\mathsf{escapingReference}` too, once the place is typed, after a
duplicated name. A `mut`, `ref` or `var` parameter, a local variable and
a `read` parameter of a type with storage keep their memory origin. A
returned reference to such a place is $`\mathsf{escapingReference}` by
the rule of a returned reference, or of a declared origin.
A `return` of a view is checked like that of a reference: the view may show
only what the origin in the result type names, or it is
$`\mathsf{escapingReference}`.
:::

:::readable MojoGrimoire.Check.withinOrigin MojoGrimoire.Check.returnsHeld
*Rule: a returned reference.* A function that returns a reference returns
one within its origin: each origin of the returned location is a
parameter the origin names, or a part of one through fields and elements
of arrays, at any depth. An element of a list has an origin of its own,
the list's interior, so returning one, or anything under one, is
$`\mathsf{escapingReference}`.
What an optional value holds is within the origin that names the value.
:::
```pins
MojoGrimoire.Check.checkIteration 16259418438977437139

MojoGrimoire.Check.checkRefCall 7817255323310439404

MojoGrimoire.Check.checkRefCall_id 8752956984408183067

MojoGrimoire.Check.locateResult 12797926848580160953

MojoGrimoire.Check.valueReturn 11207676965514805570

MojoGrimoire.Check.locatePlace 8468378615660882788

MojoGrimoire.Check.readOuterIndexBase 2217071027048450941

MojoGrimoire.Check.refOfPlace 9349383384109949717

MojoGrimoire.Check.noMemoryOrigin 1715059330498898117

MojoGrimoire.Check.refTarget 10993858139232691565

MojoGrimoire.Check.refLocated 3414694558311080052

MojoGrimoire.Check.refReturn 11924931323558428988


MojoGrimoire.Check.structMisfit 6465541099249038405

MojoGrimoire.Check.withinOrigin 10733436545980443988

MojoGrimoire.Check.refAccess 17772608628296474983

MojoGrimoire.Check.rangeResult 18303618550796402633

MojoGrimoire.Check.rangeResult.isRange 14792681227269091212

MojoGrimoire.Check.rejectHiddenIndex 14552154963137795440

MojoGrimoire.Check.checkValueCall 9861602198069956126

MojoGrimoire.Core.calleeMethod 15445872703816981238

MojoGrimoire.Check.bindReference 15840132881666990464


MojoGrimoire.Check.rejectHiddenBase 16440969006883732114

MojoGrimoire.Check.stringNoOrigin 8100945379495862056

MojoGrimoire.Check.operandTy.argumentTy 6468481563433194214

MojoGrimoire.Check.returnsPart 8520168600208928654

MojoGrimoire.Check.registerValue 7489020698177068489

MojoGrimoire.Check.returnsHeld 12570081053421788661

MojoGrimoire.Check.viewSteps 4478006189107967794

MojoGrimoire.Check.elementSteps 16341984306166186932

MojoGrimoire.Check.shownSteps 3466181069496328754

MojoGrimoire.Check.argSteps 7006682977429613535

MojoGrimoire.Check.viewShapes 116971273479771289
```
