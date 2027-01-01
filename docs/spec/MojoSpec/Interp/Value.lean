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

Values include an `Int`, an integer literal expression, a `Bool`, a
`String`, a struct with its fields, a list with its elements and
capacity, and a borrowed list iterator. An array uses a list value
whose length is fixed by its type. For example, `Array[T, N]` holds
exactly `N` elements. A location, or a part of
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
num     n_t

bool    b
string  \mathsf{String}(s)
struct  S\{f_1 = v_1, \dots, f_k = v_k\}
list    [v^*], c
listIter \mathsf{Iter}(r,n,b)
view    \mathsf{Span}(r,a,n)
none    \mathsf{None}
uninit  \bot
fn      f
pointer \mathsf{Pointer}(r) \mid \mathsf{Pointer}(n)
error   \mathsf{Error}(m)
```

$`f` is the function $`f` of the program as a value. A String carries its text $`s`.
An error carries its message $`m`.
A borrowed iterator keeps a reference $`r` to its list, the length $`n`
at creation and the direction $`b`. Copies visit the same positions and
see updates to the elements. Adding elements does not extend an existing
traversal. A consuming iterator holds the remaining list itself.
A view keeps a reference $`r` to a list or an array, the position $`a` of its
first element there and its length $`n`.
A pointer keeps the location $`r` of its target, or its address $`n`.
$`\mathsf{intLit}\ n` is the exact value of an expression made only of
integer literals; it becomes an $`\mathsf{Int}` (`narrow`) when it becomes
one. $`n_t` is a number of a type $`t` other than $`\mathsf{Int}`. $`\mathsf{None}` is what a call that returns nothing gives, and $`\bot`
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

:::readable MojoGrimoire.Interp.Value.narrow MojoGrimoire.Interp.Value.narrowFields MojoGrimoire.Interp.Value.toInt MojoGrimoire.Interp.Value.sizeOf_elem
*Definition: an integer literal becomes an integer.* An integer literal
becomes an $`\mathsf{Int}` by wrapping its exact value to 64 bits, and a
struct becomes itself with the values inside it narrowed. A list never
holds a literal: a value is narrowed when it becomes an element. Any other
value stays as it is. The integer an integer value is is itself for an
$`\mathsf{Int}`, and the wrapped value for an integer literal.
:::

:::readable MojoGrimoire.Interp.Ref MojoGrimoire.Interp.PointerTarget MojoGrimoire.Interp.Step MojoGrimoire.Interp.Value.get MojoGrimoire.Interp.Value.set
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
requires a path that reaches it. In a String, the element $`i` is a byte of its
UTF-8, and a zero byte follows the last one.
:::

:::readable MojoGrimoire.Interp.Value.follow MojoGrimoire.Interp.Value.replace MojoGrimoire.Interp.Ref.throughBytes MojoGrimoire.Interp.WindowPiece.steps MojoGrimoire.Interp.Value.bits? MojoGrimoire.Interp.Value.ofBits MojoGrimoire.Interp.numberSize MojoGrimoire.Interp.someBytes MojoGrimoire.Interp.Value.heldBytes? MojoGrimoire.Interp.Value.ofBytes MojoGrimoire.Interp.Value.throughWindow MojoGrimoire.Interp.Window.written MojoGrimoire.Interp.Value.writeWindow
*Definition: parts read as another type.* The last step of a path may read bytes
at another type (`MojoGrimoire.Interp.Window`). The value is made of the bits of
the numbers that the bytes belong to. A write changes only the bytes that it
covers, in one number or in several. An empty `Optional` of a tuple writes the number that says that it is empty, and its other bytes then hold no value. An `Optional` of a tuple can be read once that number is there. Taking such a value away changes no byte. A byte that is neither 0 nor 1 is no
`Bool`. Bytes that belong to no number can be written, with no effect, but not
read. In new memory a number may be written byte by byte, and it can be read once
each of its bytes is there.
:::

:::readable MojoGrimoire.Interp.textByte MojoGrimoire.Interp.replaceByte
*Definition: the bytes of a text.* A write to a byte of a String changes the
text. A text that would no longer be valid UTF-8 is outside the subset, and so is
a write to the zero byte.
:::

:::readable MojoGrimoire.Interp.Value.refilled
*Definition: the memory of a list.* The elements stay in the list's memory as
long as its capacity stays the same. A change of the capacity moves them to
new memory.
:::

:::readable MojoGrimoire.Interp.Value.blank MojoGrimoire.Interp.Value.blankFields MojoGrimoire.Interp.Value.empty MojoGrimoire.Interp.Value.emptyFields
*Definition: blanks.* What is left of a value taken out of its location
is its blank: for a struct with fields, the struct with each field
replaced by its blank, and $`\bot` for any other value. A blank keeps the
shape of its struct, so that its fields can be assigned one by one. A
value holds nothing when it is $`\bot`, or a struct with fields that each
hold nothing; a struct with no fields holds itself.
:::

:::readable MojoGrimoire.Interp.Value.initialized MojoGrimoire.Interp.Value.initializedFields
*Definition: initialization.* A struct is initialized when every field is
initialized, and a list or array when every element is initialized. This
includes a struct with no fields and an empty collection. The marker
$`\bot` has no value to read.
:::

:::readable MojoGrimoire.Interp.unsetName MojoGrimoire.Interp.Value.settled MojoGrimoire.Interp.Value.settledFields
*Definition: settled values.* A value is settled when each of its parts is initialized or is one
that a list was told to leave without a value (`resizeUnset`). A part that was moved away or destroyed is
neither. A list can hold any settled value.
:::

:::readable MojoGrimoire.Interp.Value.show
*Definition: printing.* `print` writes a number as its text, a
$`\mathsf{Bool}` as `True` or `False`, a String as its text without quotes, and a list or an array as its
elements written so, separated by `, ` between brackets: `[1, 2]`,
`[[True], []]`, and `[]` when it is empty. An error prints its message.
:::

:::readable MojoGrimoire.Interp.Value.ofNumber MojoGrimoire.Interp.integerValue MojoGrimoire.Interp.addressText MojoGrimoire.Interp.Value.number?
*Definition: numbers and values.* The value of a number of type
$`\mathsf{Int}` is $`\mathsf{int}\ n`, and that of any other type $`n_t`. An integer
taken as a value of an integer type wraps to it first (`integerValue`).
Conversely each of these values is a number, and so is an integer literal
expression, which is wrapped to an $`\mathsf{Int}`. No other value is. An address is written as `0x` and
its hexadecimal digits, without a sign.
:::

```pins
MojoGrimoire.Interp.Ref 10512971760788017639

MojoGrimoire.Interp.grownCapacity 16965584009872495964

MojoGrimoire.Interp.Value.fromIterable 15386847418171825076

MojoGrimoire.Interp.Value.packed 2871778738156367646

MojoGrimoire.Interp.Value 4510386862378976140

MojoGrimoire.Interp.Value.narrow 13318832776666930817

MojoGrimoire.Interp.Value.narrowFields 2057537446975173711

MojoGrimoire.Interp.Value.toInt 16251487319736681587

MojoGrimoire.Interp.Step 17601242321481856434

MojoGrimoire.Interp.Value.get 10296065116233538385

MojoGrimoire.Interp.Value.set 3099323820951346197

MojoGrimoire.Interp.Value.blank 480287294311579533

MojoGrimoire.Interp.Value.blankFields 6027357002352321080

MojoGrimoire.Interp.Value.empty 10641437029194869411

MojoGrimoire.Interp.Value.emptyFields 7850767855769802750

MojoGrimoire.Interp.Value.initialized 13066870040776843461

MojoGrimoire.Interp.Value.initializedFields 14853444540610338060

MojoGrimoire.Interp.Value.show 3843744595027837951

MojoGrimoire.Interp.Value.ofNumber 2344157479048241418

MojoGrimoire.Interp.Value.number? 5046856929837088429

MojoGrimoire.Interp.integerValue 11109169796499269420

MojoGrimoire.Interp.Value.sizeOf_elem 7232614252795918029

MojoGrimoire.Interp.PointerTarget 14570582571461561987

MojoGrimoire.Interp.Value.follow 13289506885558451021

MojoGrimoire.Interp.Value.replace 15721678214506837658

MojoGrimoire.Interp.Ref.throughBytes 17461101944268778292

MojoGrimoire.Interp.WindowPiece.steps 1904522598809366731

MojoGrimoire.Interp.Value.bits? 5497309338669747003

MojoGrimoire.Interp.Value.ofBits 3946971515034108781

MojoGrimoire.Interp.numberSize 4094949702865604514

MojoGrimoire.Interp.someBytes 10046948316445484444

MojoGrimoire.Interp.Value.heldBytes? 5151865221427771115

MojoGrimoire.Interp.Value.ofBytes 4216811123032251673

MojoGrimoire.Interp.Value.throughWindow 8452340137040216129

MojoGrimoire.Interp.Window.written 12539488055070171302

MojoGrimoire.Interp.Value.writeWindow 15363864113804966155

MojoGrimoire.Interp.textByte 6377134388614874206

MojoGrimoire.Interp.replaceByte 395040562287738097

MojoGrimoire.Interp.Value.refilled 4819404349600876201

MojoGrimoire.Interp.unsetName 4564319145923752540

MojoGrimoire.Interp.Value.settled 10851559596666555262

MojoGrimoire.Interp.Value.settledFields 8520946436551387759

MojoGrimoire.Interp.addressText 13409963617708613046
```
