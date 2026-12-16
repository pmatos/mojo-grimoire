import VersoManual
import MojoGrimoire.Interp.Value
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Value`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values: readable blocks" =>

:::moduleDocs
:::

The values of execution, and how a part of a value is read and
replaced.

A value is an `Int`, an integer literal expression, a `Bool`, a struct
with its fields, a list with its elements and capacity, or a borrowed list iterator. An array is a list value too: its length is fixed by its type,
`Array[T, N]` holding `N` elements, which validation ensures, so execution needs no value of its own for it. A location, or a part of
one, that holds no value holds `uninit`, or, when it is of a struct type
with fields, a blank: the struct with each field blank in turn. A blank
keeps the shape of the struct, so that its fields can be assigned one by
one. Cleanup of a slot skips its blank. A part of a value is named by a path
of steps through fields and elements, including the length of a list.

:::readable MojoGrimoire.Interp.Value
*Definition: values.* A value $`v` is one of:

```grammar MojoGrimoire.Interp.Value
v
int     n
intLit  n
bool    b
struct  S\{f_1 = v_1, \dots, f_k = v_k\}
list    [v^*], c
listIter \mathsf{Iter}(r,n,b)
none    \mathsf{None}
uninit  \bot
fn      f
error   \mathsf{Error}(m)
```

$`f` is the function $`f` of the program as a value. An error carries its message $`m`.
A borrowed iterator keeps a reference $`r` to its list, the length $`n`
at creation and the direction $`b`. Copies visit the same positions and
see updates to the elements. Adding elements does not extend an existing
traversal. A consuming iterator holds the remaining list itself.
$`\mathsf{intLit}\ n` is the exact value of an expression made only of
integer literals; it becomes an $`\mathsf{Int}` (`narrow`) when it becomes
one. $`\mathsf{None}` is what a call that returns nothing gives, and $`\bot`
marks a location, or a field, that holds no value: before its first
assignment, or after its value was moved out. A location of a struct type
with fields that holds no value holds its blank instead, as the next
blocks say.
:::

:::readable MojoGrimoire.Interp.Value.packed MojoGrimoire.Interp.Value.fromIterable MojoGrimoire.Interp.grownCapacity
*Storage of a list.* The capacity $`c` is the number of element slots.
Only the occupied slots hold values. A literal, a list constructed
from an iterable and a strided slice start with one slot per element.
An explicit copy or a transfer preserves capacity. To fit a new length
$`n > c`, an insertion, an extension or a resize takes the greater of
$`2c` and $`n` slots. A length that already fits leaves capacity alone.
Changing an element preserves the capacity of the enclosing list.
Equality, ordering, printing and destruction only visit live elements.
:::

:::readable MojoGrimoire.Interp.Value.narrow MojoGrimoire.Interp.Value.narrowList MojoGrimoire.Interp.Value.narrowFields MojoGrimoire.Interp.Value.toInt
*Definition: an integer literal becomes an integer.* An integer literal
becomes an $`\mathsf{Int}` by wrapping its exact value to 64 bits; a list
or a struct becomes itself with the values inside it narrowed. Any other
value stays as it is. The integer an integer value is is itself for an
$`\mathsf{Int}`, and the wrapped value for an integer literal.
:::

:::readable MojoGrimoire.Interp.trivialType MojoGrimoire.Interp.trivialStructs
*Trivial destruction.* An integer, a Boolean, a function or `None` needs
no destruction. An array inherits this property from its element type.
A struct needs no destruction if it has no destructor and each field
needs none. A list owns its storage. A moved element has already left
its slot.
:::

:::readable MojoGrimoire.Interp.Ref MojoGrimoire.Interp.Step MojoGrimoire.Interp.Value.get MojoGrimoire.Interp.Value.set
*Definition: parts of a value.* A path of steps names a part of a value:
each step selects a struct field, a list's `_len`, or an element of a list
or array. Reading `_len` gives the number of elements. Writing it
retains that many leading elements and the same capacity. The length
cannot be negative or expose uninitialized slots. A raw write runs no
destructors, so it cannot discard a live element that needs one. An array is a list value whose length is the size $`N` of
its type $`\mathsf{Array}[t, N]`, which validation ensures.
Looking up a path through $`\bot` also gives $`\bot`, so a reference
to an element of a moved list still reports a read of an absent value.
Otherwise a lookup fails when the path names no part. Replacing a part
requires a path that reaches it.
:::

:::readable MojoGrimoire.Interp.Value.blank MojoGrimoire.Interp.Value.blankFields MojoGrimoire.Interp.Value.empty MojoGrimoire.Interp.Value.emptyFields
*Definition: blanks.* What is left of a value taken out of its location
is its blank: for a struct with fields, the struct with each field
replaced by its blank, and $`\bot` for any other value. A blank keeps the
shape of its struct, so that its fields can be assigned one by one. A
value holds nothing when it is $`\bot`, or a struct with fields that each
hold nothing; a struct with no fields holds itself.
:::

:::readable MojoGrimoire.Interp.Value.initialized MojoGrimoire.Interp.Value.initializedFields MojoGrimoire.Interp.Value.initializedElems
*Definition: initialization.* A struct is initialized when every field is
initialized, and a list or array when every element is initialized. This
includes a struct with no fields and an empty collection. The marker
$`\bot` has no value to read.
:::

:::readable MojoGrimoire.Interp.Value.show
*Definition: printing.* `print` writes an $`\mathsf{Int}` in decimal, a
$`\mathsf{Bool}` as `True` or `False`, and a list or an array as its
elements written so, separated by `, ` between brackets: `[1, 2]`,
`[[True], []]`, and `[]` when it is empty. An error prints its message.
:::

```pins
MojoGrimoire.Interp.trivialStructs 3253124860812967544

MojoGrimoire.Interp.trivialType 14489553411593457978

MojoGrimoire.Interp.Ref 10512971760788017639

MojoGrimoire.Interp.grownCapacity 11059263460611305980

MojoGrimoire.Interp.Value.fromIterable 5926424936953431232

MojoGrimoire.Interp.Value.packed 658256562591058853

MojoGrimoire.Interp.Value 11879573391209547180

MojoGrimoire.Interp.Value.narrow 7116945087595741044

MojoGrimoire.Interp.Value.narrowList 7091505305601234052

MojoGrimoire.Interp.Value.narrowFields 1607708793633781147

MojoGrimoire.Interp.Value.toInt 3406266201247642036

MojoGrimoire.Interp.Step 11790838311114371513

MojoGrimoire.Interp.Value.get 11579111492460418551

MojoGrimoire.Interp.Value.set 6042449424022305964

MojoGrimoire.Interp.Value.blank 18231134254725429467

MojoGrimoire.Interp.Value.blankFields 5861370613691964971

MojoGrimoire.Interp.Value.empty 14987716485111169941

MojoGrimoire.Interp.Value.emptyFields 9824977049308823509

MojoGrimoire.Interp.Value.initialized 14454911315561051073

MojoGrimoire.Interp.Value.initializedFields 15885648977083793936

MojoGrimoire.Interp.Value.initializedElems 798360869285900260

MojoGrimoire.Interp.Value.show 16058968665834896962
```
