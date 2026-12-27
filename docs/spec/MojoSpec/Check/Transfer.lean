import VersoManual
import MojoGrimoire.Check.Transfer
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Transfer`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Reading and transferring: readable blocks" =>

:::moduleDocs
:::

Reading a place as a value, and transferring the value out of it, Mojo's
`p^`. A read copies the value implicitly, unless the place's location is
used, as a comparison of arrays or lists uses its operands.
An explicit copy, `p.copy()`, needs a type that can be copied.
A transfer needs a value with an origin of its own, initialized, in a
variable that the function owns or holds `mut`, and leaves the place
uninitialized.

:::readable MojoGrimoire.Check.touchedAfterMove
Moving a field from a whole owner touches the field and the owner.
A field also inherits a touch from an enclosing part unless that part
or one between it and the field has since moved whole. Moving a variable
whole clears its touches.
:::

:::readable MojoGrimoire.Check.isLibraryTy MojoGrimoire.Check.inLibraryMethod MojoGrimoire.Check.inLibraryValue
*Definition: the library's own functions.* The body of a method of a library type may do what the
declaration of the type promises, whatever the bounds of the values that it holds say. It is known by
its `self`, or by a field of a library type that it names.
:::

:::readable MojoGrimoire.Check.requireImplicitCopy MojoGrimoire.Check.requireCopyable MojoGrimoire.Check.copyLast MojoGrimoire.Check.copyPlace MojoGrimoire.Check.unownedPlace MojoGrimoire.Check.noOwnOrigin MojoGrimoire.Check.originless MojoGrimoire.Check.heldByValue MojoGrimoire.Check.rejectOriginless MojoGrimoire.Check.givesValue MojoGrimoire.Check.fieldOfValue MojoGrimoire.Check.fieldOfSubscript MojoGrimoire.Check.subscriptTransfer MojoGrimoire.Check.requireMovable MojoGrimoire.Check.requireTransferable MojoGrimoire.Check.markMoved MojoGrimoire.Check.loadStanding MojoGrimoire.Check.transferPlace MojoGrimoire.Check.requireStorable
*Rule: reading and moving a place.* Using a place $`p` as a value copies it
implicitly: $`p` must be initialized, and its type implicitly copyable,
while copies are checked (`copyChecks`); a struct copied so must lead to
no rejected cycle when it is copied (`copyCycle`), and such a cycle is
rejected at the struct on it, before the declarations that follow. Copying it explicitly,
$`p.\mathsf{copy}()`, needs a copyable type (`requireCopyable`): a list
or an array whose element type cannot be copied is `violatedConstraint`, or `unprovenConstraint` where
only the bounds of a type parameter do not tell (`lacksEvidence`),
so is a tuple with such an element, and a struct that cannot be copied is
`notCopyable`. A check that reports an implicit
copy, or a rejected cycle that a copy finds, is run again without copies
(`copyLast`), and another error that it
finds comes first: Mojo reports a copy once the types fit.
Transferring it, $`p\,\hat{}`, needs $`p` initialized and a variable
that the function owns or holds `mut`. This includes the element taken
by a consuming loop, even though its binding is fixed. A `read` or `ref`
parameter gives `transferFromBorrowed`. After the transfer $`p` is uninitialized and
holds nothing, and its path is added to $`M`. A transfer among the elements of a literal built where it
stands leaves its place so once that literal is built (`loadStanding`),
so `var q: List[List[Int]] = [b^]` followed by `print(b)` is
$`\mathsf{uninitializedUse}`. The parts of $`T` strictly below
it and of $`P` at or below it are removed, and $`T` records the touches
of this move (`touchedAfterMove`). The transfer of a constant
(`constantPlace`) is $`\mathsf{transferFromConstant}`. The value in $`p` must have an origin
of its own. An element of a list or an
array, or a part of one, cannot be transferred out, nor can a value
through a reference bound with `ref`, even one that may be changed, nor
a subscript of a struct that declares `__getitem__`, a call of the getter
(`subscriptTransfer`). Mojo rejects all of them alike (`transferFromElement`), once the place has a
type and before anything else; a struct with no getter is no list
($`\mathsf{notAList}`). So is `x.m^` for a method `m`, whether `x` is a value or a
type. The name of a type is no variable, nor is a constant,
such as `3`, `"a"` or `1 < 2` (`transferFromConstant`). What an optional value that a call gives holds can only be borrowed, so `make()[]^` is
`transferFromBorrowed` (`heldByValue`). Its later errors, which such a transfer
comes before, are the use of an uninitialized or invalidated value and a
constant index out of range. These conditions, without the move, are
what $`q\,\hat{}` before a field or a method needs of $`q`. While the place
is only typed, the origin and the right to change the variable are what it
needs (`requireMovable`), unless the value is used by value. A value whose
type lacks `Movable` (`lacksBound`) cannot become the value of another place,
$`\mathsf{notMovable}` (`requireStorable`), but a call takes it where it stands,
as its argument or its receiver.

A field of a value that a call gives, at any depth, but no element of a
tuple, is a part of a temporary (`fieldOfValue`). Where it is borrowed,
`make().part^` is `make().part`: the temporary dies whole, when it would
without `^`. Where the value would be taken, the temporary would be left in
part, which is $`\mathsf{partiallyDestroyed}`, found with the other errors
of what dies at the end.

A subscript `s[i]` that a getter reads and a setter writes is neither a value nor a place in memory.
So `s[i].part^` is $`\mathsf{transferFromElement}`, also where the field would only be
borrowed. With no setter, `s[i]` is a value that a call gives.
:::

:::readable MojoGrimoire.Check.usePlace
*Rule: using a place.* A place whose location is used, as a comparison
of arrays or lists uses its operands, is read, uncopied;
any other use copies it implicitly.
:::

:::readable MojoGrimoire.Check.requireOwnOrigin
*Rule: what may be transferred.* `p^` needs a value with an origin of its own
(`noOwnOrigin`). This is checked once `p` has a type: before it is asked whether
the value is initialized, before a constant index is checked, and before the
parameter that `p^` is passed to is looked at.
:::

```pins
MojoGrimoire.Check.requireOwnOrigin 11476320071667334749

MojoGrimoire.Check.requireImplicitCopy 1763402909695428831

MojoGrimoire.Check.copyLast 3655150698442419146

MojoGrimoire.Check.copyPlace 3917276739886927738

MojoGrimoire.Check.noOwnOrigin 16411715380558339810

MojoGrimoire.Check.requireMovable 6379374331640137610

MojoGrimoire.Check.requireTransferable 5452330665281767408

MojoGrimoire.Check.touchedAfterMove 14094494737293033502

MojoGrimoire.Check.markMoved 2452074930023304449

MojoGrimoire.Check.loadStanding 6082509315572031837

MojoGrimoire.Check.transferPlace 8943568140915056324

MojoGrimoire.Check.usePlace 16086786302874762867

MojoGrimoire.Check.requireCopyable 15555056516418566986

MojoGrimoire.Check.subscriptTransfer 5690115373076572220

MojoGrimoire.Check.originless 10481888663176306343

MojoGrimoire.Check.givesValue 12750016949641893272

MojoGrimoire.Check.fieldOfValue 13605620759153962715

MojoGrimoire.Check.requireStorable 15248205082827238355

MojoGrimoire.Check.isLibraryTy 16992510156173610793

MojoGrimoire.Check.inLibraryMethod 10875532605987221622

MojoGrimoire.Check.inLibraryValue 3936136112052047994

MojoGrimoire.Check.unownedPlace 180948599096746387

MojoGrimoire.Check.fieldOfSubscript 10926119768627799199

MojoGrimoire.Check.heldByValue 11640309005517827150

MojoGrimoire.Check.rejectOriginless 7197666531145509772
```
