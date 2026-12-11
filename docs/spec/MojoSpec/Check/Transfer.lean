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

:::readable MojoGrimoire.Check.requireImplicitCopy MojoGrimoire.Check.requireCopyable MojoGrimoire.Check.copyLast MojoGrimoire.Check.copyLastIfList MojoGrimoire.Check.copyLastIfList_list MojoGrimoire.Check.copyLastIfList_other MojoGrimoire.Check.copyPlace MojoGrimoire.Check.noOwnOrigin MojoGrimoire.Check.requireTransferable MojoGrimoire.Check.markMoved MojoGrimoire.Check.transferPlace
*Rule: reading and moving a place.* Using a place $`p` as a value copies it
implicitly: $`p` must be initialized, and its type implicitly copyable,
while copies are checked (`copyChecks`). Copying it explicitly,
$`p.\mathsf{copy}()`, needs a copyable type (`requireCopyable`): a list
or an array whose element type cannot be copied is `violatedConstraint`,
and a struct that cannot be copied is `notCopyable`. A check that reports an implicit
copy is run again without copies (`copyLast`), and another error that it
finds comes first: Mojo reports a copy once the types fit. A list literal
used as the index of a list reports its misfit before its elements'
copies (`copyLastIfList`), since it fits no `__getitem__` overload; an
index of an array, or of another type, keeps the elements' copies first.
Transferring it, $`p\,\hat{}`, needs $`p` initialized and a variable
that the function may change, owned or held `mut`, not a `read` or `ref`
parameter (`transferFromBorrowed`); afterwards $`p` is uninitialized and
holds nothing, its path is added to $`M`, the part of $`H` above it, if
any, to $`T`, the parts of $`T` strictly below it and of $`P` at or below
it are removed, and a variable moved out whole keeps nothing in $`T`. The
value in $`p` must have an origin of its own: an element of a list or an
array, or a part of one, cannot be transferred out, nor can a value
through a reference bound with `ref`, even one that may be changed. Mojo rejects both alike (`transferFromElement`), once the place has a
type and before anything else. Its later errors, which such a transfer
comes before, are the use of an uninitialized or invalidated value and a
constant index out of range. These conditions, without the move, are
what $`q\,\hat{}` before a field or a method needs of $`q`.
:::

:::readable MojoGrimoire.Check.usePlace
*Rule: using a place.* A place whose location is used, as a comparison
of arrays or lists uses its operands, is read, uncopied;
any other use copies it implicitly.
:::

```pins
MojoGrimoire.Check.requireImplicitCopy 4845250065642132361

MojoGrimoire.Check.copyLast 13009774490296728274

MojoGrimoire.Check.copyLastIfList 14776045827529674553

MojoGrimoire.Check.copyLastIfList_list 10186316974565787411

MojoGrimoire.Check.copyLastIfList_other 10861164778572320463

MojoGrimoire.Check.copyPlace 6536136989762694016

MojoGrimoire.Check.noOwnOrigin 14360738230199325812

MojoGrimoire.Check.requireTransferable 2250282976008239027

MojoGrimoire.Check.markMoved 7737587736386697918

MojoGrimoire.Check.transferPlace 1690593287825964560

MojoGrimoire.Check.usePlace 173479358898358411

MojoGrimoire.Check.requireCopyable 15485416038419570183
```
