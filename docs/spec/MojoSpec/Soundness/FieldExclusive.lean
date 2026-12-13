import VersoManual
import MojoGrimoire.Soundness.FieldExclusive
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Exclusivity of borrowed fields" =>

:::moduleDocs
:::

Suppose a caller passes `p.left` as `q`. In a further call, `q.a` and `q.b` can both be mutable arguments. They share a cell and the path to `p.left`, but neither field contains the other. Passing `q` together with `q.a` would overlap.

:::readable MojoGrimoire.Soundness.FieldOrigin MojoGrimoire.Soundness.intElemBool_fields MojoGrimoire.Soundness.locationArgs_fields
A direct borrow starts at a variable, follows zero or more fields and keeps the resulting path. A chain of fields cannot select an element of an integer. A mutable borrow requires permission to change that variable. Each such argument contributes one location for exclusivity, described by the variable and its fields. A reference introduced with `ref` has a separate rule.
:::

:::readable MojoGrimoire.Soundness.fieldShapePrefix MojoGrimoire.Soundness.fieldOverlap
Two overlapping paths in the store must start from overlapping parts. When the starting part is the same, removing its path leaves one field path a prefix of the other. The corresponding shapes then overlap as well.
:::

:::readable MojoGrimoire.Soundness.fieldArgumentsApart
Suppose the locations of a call satisfy exclusivity. For two direct borrows starting at one variable, overlap then requires both to be reads. For distinct variables whose parts overlap, the caller's frame makes both variables read-only, so neither can supply a mutable argument. Other arguments can lie between these two.
:::

:::readable MojoGrimoire.Soundness.argumentAt MojoGrimoire.Soundness.PlacesApart.ofChecked
Each place received at binding time must come from the expression at its position. Matching occurrences in order keeps repeated arguments distinct. Under this correspondence and matching arity, exclusivity of the call supplies the disjointness required for binding. Copies and temporaries supply no place to compare.
:::

:::readable MojoGrimoire.Soundness.FieldBindings MojoGrimoire.Soundness.noBack_of_noTemps MojoGrimoire.Soundness.bindFields
Bind the parameters in the store left by the last argument. A scalar copy occupies a fresh cell. A read-only struct temporary uses a cell already allocated for that argument, outside all the caller's bindings. If there are no temporaries, there is nothing to copy back. Each mutable binding must refer to the caller's place at the corresponding argument position.
:::

```pins
MojoGrimoire.Soundness.FieldOrigin 15021451775419440381

MojoGrimoire.Soundness.locationArgs_fields 6406813982103609401

MojoGrimoire.Soundness.fieldShapePrefix 18002965540391299660

MojoGrimoire.Soundness.fieldOverlap 12863368338453331117

MojoGrimoire.Soundness.fieldArgumentsApart 14183387942717929170

MojoGrimoire.Soundness.argumentAt 12520902795782605519

MojoGrimoire.Soundness.PlacesApart.ofChecked 1419939008634529878

MojoGrimoire.Soundness.intElemBool_fields 7356581418850109706

MojoGrimoire.Soundness.FieldBindings 10229919110745939408

MojoGrimoire.Soundness.noBack_of_noTemps 2973829728040925935

MojoGrimoire.Soundness.bindFields 10963201604675305066
```
