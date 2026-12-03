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

:::moduleDocs (fingerprint := "10147281626438305907")
:::

The values of the interpreter, and how a part of a value is read and
replaced.

A value is an `Int`, a `Bool`, a struct with its fields, or a list with its
elements. An array is a list value too: its length is fixed by its type,
`Array[T, N]` holding `N` elements, which the checker ensures, so the
interpreter needs no value of its own for it. A location, or a part of
one, that holds no value holds `uninit`, or, when it is of a struct type
with fields, a blank: the struct with each field blank in turn. A blank
keeps the shape of the struct, so that its fields can be assigned one by
one. Cleanup of a slot skips its blank. A part of a value is named by a path
of steps: a field of a struct, or an element of a list or an array.

:::readable MojoGrimoire.Interp.Value (fingerprint := "6154955959241713508")
*Definition: values.* A value $`v` is one of:

```grammar MojoGrimoire.Interp.Value
v
int     n
bool    b
struct  S\{f_1 = v_1, \dots, f_k = v_k\}
list    [v^*]
none    \mathsf{None}
uninit  \bot
```

$`\mathsf{None}` is what a call that returns nothing gives, and $`\bot`
marks a location, or a field, that holds no value: before its first
assignment, or after its value was moved out. A location of a struct type
with fields that holds no value holds its blank instead, as the next
blocks say.
:::

:::readable MojoGrimoire.Interp.Step MojoGrimoire.Interp.Value.get MojoGrimoire.Interp.Value.set (fingerprint := "6172132621013131080")
*Definition: parts of a value.* A path of steps names a part of a value:
each step is a field of a struct, or the element at a position of a list
or an array. An array is a list value whose length is the size $`N` of
its type $`\mathsf{Array}[t, N]`, which the checker ensures.
Looking up a path through $`\bot` also gives $`\bot`, so a reference
to an element of a moved list still reports a read of an absent value.
Otherwise a lookup fails when the path names no part. Replacing a part
requires a path that reaches it.
:::

:::readable MojoGrimoire.Interp.Value.blank MojoGrimoire.Interp.Value.blankFields MojoGrimoire.Interp.Value.empty MojoGrimoire.Interp.Value.emptyFields (fingerprint := "7131533462023666111")
*Definition: blanks.* What is left of a value taken out of its location
is its blank: for a struct with fields, the struct with each field
replaced by its blank, and $`\bot` for any other value. A blank keeps the
shape of its struct, so that its fields can be assigned one by one. A
value holds nothing when it is $`\bot`, or a struct with fields that each
hold nothing; a struct with no fields holds itself.
:::

:::readable MojoGrimoire.Interp.Value.initialized MojoGrimoire.Interp.Value.initializedFields MojoGrimoire.Interp.Value.initializedElems (fingerprint := "7990914504691204029")
*Definition: initialization.* A struct is initialized when every field is
initialized, and a list or array when every element is initialized. This
includes a struct with no fields and an empty collection. The marker
$`\bot` has no value to read.
:::

:::readable MojoGrimoire.Interp.Value.show (fingerprint := "16992733688740114149")
*Definition: printing.* `print` writes an $`\mathsf{Int}` in decimal, a
$`\mathsf{Bool}` as `True` or `False`, and a list or an array as its
elements written so, separated by `, ` between brackets: `[1, 2]`,
`[[True], []]`, and `[]` when it is empty.
:::
