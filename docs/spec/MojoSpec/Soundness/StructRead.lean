import VersoManual
import MojoGrimoire.Soundness.StructRead
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Reading the fields of a struct" =>

:::moduleDocs
:::

To read `x.f.g`, follow the path of `x` in its cell and then the fields `f` and `g`. A temporary that holds a whole value is cleared and its value destroyed, which leaves its blank in the cell and changes nothing else.

:::readable MojoGrimoire.Soundness.fieldSteps
*Definition: the steps of a place of fields.* `x.f.g` starts from the variable `x` and follows the fields `f` and `g`, in order. Any other place has no such steps.
:::

:::readable MojoGrimoire.Soundness.placeRef_fields
Locating a field appends the field steps to the variable's path in its cell and changes nothing.
:::

:::readable MojoGrimoire.Soundness.fieldValue
A place of fields of a variable bound at a part of a cell that holds a whole value reaches a scalar of the type its path leads to, and reading it as a value changes nothing.
:::

:::readable MojoGrimoire.Soundness.destroyWhole MojoGrimoire.Soundness.destroyFields MojoGrimoire.Soundness.destroyTemp
In a program with no destructor, destroying a whole value, or the fields of one in order, changes nothing, and destroying a temporary that holds a whole value leaves its blank in its cell and changes nothing else.
:::

```pins
MojoGrimoire.Soundness.fieldSteps 17760194847854580726

MojoGrimoire.Soundness.placeRef_fields 3454373098284631764

MojoGrimoire.Soundness.fieldValue 10028142950931892725

MojoGrimoire.Soundness.destroyWhole 13377599122019279831

MojoGrimoire.Soundness.destroyFields 3051623154990557482

MojoGrimoire.Soundness.destroyTemp 11832609867970790365
```
