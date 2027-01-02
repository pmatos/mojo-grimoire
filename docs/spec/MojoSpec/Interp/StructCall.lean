import VersoManual
import MojoGrimoire.Interp.StructCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.StructCall`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Method calls and a struct's own copies and moves: readable blocks" =>

:::moduleDocs
:::

A struct may declare how its values are copied and moved, with an
initializer whose parameter after `out self` is keyword-only:
`__init__(out self, *, copy: Self)` and `__init__(out self, *, deinit move: Self)`.

:::readable MojoGrimoire.Interp.runInit
*Definition: running a copy or a move initializer.* The initializer runs
as a construction does: `self` starts with no field set, the argument
follows it, and the value is what `self` holds at the end.
:::

:::readable MojoGrimoire.Interp.copyValue MojoGrimoire.Interp.moveValue MojoGrimoire.Interp.ownsInits MojoGrimoire.Interp.copied MojoGrimoire.Interp.moved MojoGrimoire.Interp.movedElement MojoGrimoire.Interp.literalOf MojoGrimoire.Interp.listFrom
*Rule: copying and moving a value.* A copy of a struct that declares a
copy initializer runs it, with `copy` borrowing the value copied: the
source is left as it was. A move of a struct that declares a move
initializer runs it, with `move` taking the value moved, so that its
destructor does not run. A struct with no initializer of its own copies
or moves each field in turn, what an `Optional`, a variant or a `union` holds included, and
a list copies each element, so that a field or an element with an initializer of
its own runs it. An array holds its elements itself, so a move of one moves each
value in it. A list moves as a whole, and nothing in it moves. An empty `Optional` has nothing to copy or to move.

An `Optional` needs no flag when what it holds has a pattern of bytes to spare, as a tuple with a `String`, a pointer or a
descriptor of a file has. Then a move takes the value out and puts it into the new `Optional`, which moves it twice, and a copy
moves the value that it made. In a
program that declares no such initializer, a copy or a move is the value
itself.
A view is copied as it is. A list made from the elements of another value
holds copies of them, made in their order: each is copied, then moved
three times on its way into the list, before the next one is copied. The
other value is only borrowed. If the call makes it, it is destroyed once
the list is done, and after the list itself when nothing uses the list.
:::

:::readable MojoGrimoire.Interp.takesValue MojoGrimoire.Interp.movedFrom MojoGrimoire.Interp.bound MojoGrimoire.Interp.fieldsMoved
*Rule: where a value moves.* A value taken out of a place, by `p^` or by
a variable's last use, moves into the variable that a declaration binds,
the place that an assignment writes and the result of `return`. A value
that a call or a construction makes goes there with no move. A `var`
parameter takes its argument where it is, with no move. Each field of a fieldwise construction
moves into the struct, after the places that die at the construction,
from the parameter that took it. A `for` over a list it owns moves each
element out of the list into the loop's variable. A case of a `match` moves each
part that it takes, but not the whole value, which only gets another name. A
pattern in `[…]` takes a variable where it is: `[a, b] = xs^` does not move `xs`. No
move initializer runs either for a variable whose move is not made (`silentOf`), while the
value of a call that may raise can need one (`movedIn`).
:::

:::readable MojoGrimoire.Interp.heldAtTop MojoGrimoire.Interp.heldAtTop.given MojoGrimoire.Interp.storeMoved MojoGrimoire.Interp.endHeld MojoGrimoire.Interp.storeSelf
*Rule: what an assignment does to its value.* $`p = e` finds $`p` once, before
it evaluates $`e`. It then destroys the old value of $`p`, if there still is
one, and $`p` holds the value of $`e`. A value that $`e` makes is built in
$`p`, with no move, when nothing else needed $`p` until then. It is built apart
and moves into $`p`, after everything that the statement destroys before the
store, in these cases:

- $`p` held its old value while the operation at the top of $`e` ran, as in
  `a = f(a)`, in `a = f(a^)`, and for every element of a list, or other
  values die between that operation and the store (`heldAtTop`);
- that operation is a call that may raise (`raisesAtTop`), so that $`p` is
  written only when there is a value for it, unless it is the first value of a variable that
  lives in one line (`builtIn`). The call of `__next__` that a loop
  makes for its next element is none of these (`isNextElement`).

A call that returns a reference makes no value (`refersAtTop`): the copy of
what it refers to is made once the call is done. So neither case holds for it
unless the old value of $`p` outlives the copy, because the reference may
refer to it. A copy that only copies bits (`bitCopied`) is made in $`p` even
then, and never moves.

What only an error of an operation still needed dies once the operation has
its result, before that result is stored (`endHeld`). A path may have moved
such a value away or never made it: then nothing dies.
So dies the old value of a place that takes a copy of what a call refers to,
when the call may raise: after the call, and before the copy.

A value that $`e` takes out of a place always moves. In `a = a`, `a = a^`,
`h.k = h.k` and `h.k = h.k^` nothing is copied or destroyed: the value moves
out of its place and back (`assignsSelf`, `storeSelf`).
:::

:::readable MojoGrimoire.Interp.constructWith
*Definition: a construction.* A struct with `__init__` is built in a
location holding the struct with blank fields, passed as `out self`
before the arguments. The value then moves out of that location, and an address
of a list that `__init__` kept leads to the list where it goes. A struct with
no initializer, such as a `@fieldwise_init` one, is built from its arguments, each field then moved
into place. The arguments are read in the order of the parameters
(`calleeTurns`), and the places that die before the call die after that. A
tuple takes a variable at its last use as a list literal does: the value moves
out of the variable, and then into the tuple.
:::

:::readable MojoGrimoire.Interp.returnedValue
*Rule: what `return` gives.* In a function that returns a value,
`return x` of a variable that the function owns moves the value out of
`x`; of one that it borrows, it copies it. Any other value moves from
where it was taken, as the section on where a value moves says.
:::

:::readable MojoGrimoire.Interp.methodCallWith
*Definition: a method call on a place.* A method of the standard
library's, of a list, of a sequence or of a pointer runs as such; the comparison of a
struct's fields compares them; any other method of a struct is called
with its receiver located and its arguments loaded, after the places
that die before the call. What the call made is released when the method
returns, and when it raises. The two steps of `sort` move one element of a
list, an array or what a view shows where it is, by its move initializer, and exchange two
elements, whose moves are steps of their own. An element that a loop made
itself gets its name with no move. `unsafe_ptr()` gives a pointer to the
first element of a list, an array or a view, or to the first byte of a String,
which `as_c_string_span()` gives as a text for a C function. `_storage_ptr()` of a list gives the first too, and
`_unsafe_next_uninit_ptr()` a pointer to the place behind its last element.

A method takes its receiver from the first input, skipping a leading
result. It gets that input by reference, or a copy for a `var self` and,
when it is used by value, for a `read self`; a `var self` on
$`q\,\hat{}` moves the value of $`q`, leaving its blank behind once the
arguments' late getters and the other operands are read.

Among the methods of a list, `append` adds a value at the end of a list, `pop()` removes
the last element and gives it back, failing with
$`\mathsf{indexOutOfBounds}` on an empty list, `pop(i)` evaluates $`i`,
then removes the element at the position $`i` names and gives it back,
failing with $`\mathsf{indexOutOfBounds}` when $`i` is negative or past
the last element, the other methods of a list run as the section on the
methods of a list says, destroying what they take out, and then the
temporaries that `resize`, `count` and `__contains__` read. Derived
equality compares the borrowed operands field by field, stopping at the
first difference.
The call `Pointer(to=p)` locates `p` and gives a pointer to that location.
:::

```pins
MojoGrimoire.Interp.returnedValue 6400059855666482293

MojoGrimoire.Interp.constructWith 2045327504826275857

MojoGrimoire.Interp.runInit 11149306946885941843

MojoGrimoire.Interp.copyValue 9761269616974352399

MojoGrimoire.Interp.moveValue 14576306778684216057

MojoGrimoire.Interp.ownsInits 7287737793131614972

MojoGrimoire.Interp.copied 9297705843824337253

MojoGrimoire.Interp.moved 10185995154757997881

MojoGrimoire.Interp.takesValue 13612540029528511093

MojoGrimoire.Interp.movedFrom 7547423013609794865

MojoGrimoire.Interp.fieldsMoved 14873679296101328821

MojoGrimoire.Interp.methodCallWith 11452608556529435038

MojoGrimoire.Interp.heldAtTop 11942145099398578452

MojoGrimoire.Interp.heldAtTop.given 6345484114529851653

MojoGrimoire.Interp.storeMoved 5372841951796976486

MojoGrimoire.Interp.storeSelf 6033724966122723984

MojoGrimoire.Interp.listFrom 219676791120516256

MojoGrimoire.Interp.movedElement 13628736097365009839

MojoGrimoire.Interp.literalOf 12492027251311778131

MojoGrimoire.Interp.bound 3366501384761380678

MojoGrimoire.Interp.endHeld 12911813657951304750
```
