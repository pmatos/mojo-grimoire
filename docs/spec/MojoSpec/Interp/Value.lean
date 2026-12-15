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
with its fields, or a list with its elements. An array is a list value too: its length is fixed by its type,
`Array[T, N]` holding `N` elements, which validation ensures, so execution needs no value of its own for it. A location, or a part of
one, that holds no value holds `uninit`, or, when it is of a struct type
with fields, a blank: the struct with each field blank in turn. A blank
keeps the shape of the struct, so that its fields can be assigned one by
one. Cleanup of a slot skips its blank. A part of a value is named by a path
of steps: a field of a struct, or an element of a list or an array.

:::readable MojoGrimoire.Interp.Value
*Definition: values.* A value $`v` is one of:

```grammar MojoGrimoire.Interp.Value
v
int     n
intLit  n
bool    b
struct  S\{f_1 = v_1, \dots, f_k = v_k\}
list    [v^*]
none    \mathsf{None}
uninit  \bot
fn      f
error   \mathsf{Error}(m)
```

$`f` is the function $`f` of the program as a value. An error carries its message $`m`.
$`\mathsf{intLit}\ n` is the exact value of an expression made only of
integer literals; it becomes an $`\mathsf{Int}` (`narrow`) when it becomes
one. $`\mathsf{None}` is what a call that returns nothing gives, and $`\bot`
marks a location, or a field, that holds no value: before its first
assignment, or after its value was moved out. A location of a struct type
with fields that holds no value holds its blank instead, as the next
blocks say.
:::

:::readable MojoGrimoire.Interp.Value.narrow MojoGrimoire.Interp.Value.narrowList MojoGrimoire.Interp.Value.narrowFields MojoGrimoire.Interp.Value.toInt
*Definition: an integer literal becomes an integer.* An integer literal
becomes an $`\mathsf{Int}` by wrapping its exact value to 64 bits; a list
or a struct becomes itself with the values inside it narrowed. Any other
value stays as it is. The integer an integer value is is itself for an
$`\mathsf{Int}`, and the wrapped value for an integer literal.
:::

:::readable MojoGrimoire.Interp.Step MojoGrimoire.Interp.Value.get MojoGrimoire.Interp.Value.set
*Definition: parts of a value.* A path of steps names a part of a value:
each step is a field of a struct, or the element at a position of a list
or an array. An array is a list value whose length is the size $`N` of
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
MojoGrimoire.Interp.Value 8987421499954359025

MojoGrimoire.Interp.Value.narrow 8936479034701086430

MojoGrimoire.Interp.Value.narrowList 7091505305601234052

MojoGrimoire.Interp.Value.narrowFields 1607708793633781147

MojoGrimoire.Interp.Value.toInt 10082370813361764150

MojoGrimoire.Interp.Step 8002877376127268392

MojoGrimoire.Interp.Value.get 12344575677346430733

MojoGrimoire.Interp.Value.set 11570157321442692588

MojoGrimoire.Interp.Value.blank 17653089077214201915

MojoGrimoire.Interp.Value.blankFields 5861370613691964971

MojoGrimoire.Interp.Value.empty 12405017776066535794

MojoGrimoire.Interp.Value.emptyFields 9824977049308823509

MojoGrimoire.Interp.Value.initialized 15085187490314009176

MojoGrimoire.Interp.Value.initializedFields 15885648977083793936

MojoGrimoire.Interp.Value.initializedElems 798360869285900260

MojoGrimoire.Interp.Value.show 10300846292995998716
```
