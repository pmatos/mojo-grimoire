import VersoManual
import MojoGrimoire.Check.FieldPassing
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Borrowing parts of a variable" =>

:::moduleDocs
:::

A call can borrow several parts of one variable. For instance, for a pair `p` it can change `p.a` and `p.b` through two mutable parameters. If one parameter borrows `p` itself and another borrows `p.a`, both must be reads.

:::readable MojoGrimoire.Check.locationArgs_direct
A direct borrow of a place with a known shape contributes exactly one location with that shape, provided the place is not an element of an integer.
:::

:::readable MojoGrimoire.Check.locationArgs_prepend MojoGrimoire.Check.locationArgs_selected
The first argument contributes its locations before those of the remaining arguments. Selecting arguments that each contribute a single location therefore selects those locations in the same order, even when other arguments contribute no location.
:::

:::readable MojoGrimoire.Check.checkExclusive_direct MojoGrimoire.Check.directArguments_read
When two direct borrows start from the same variable, their paths overlap if one is a prefix of the other. In that case neither can be mutable. This restriction applies in either order, even with other arguments between the borrows.
:::

:::readable MojoGrimoire.Check.checkExprAs_arguments
For a valid call expression with a resolved signature, the locations and parameter matches are determined from the state before the call. The locations satisfy exclusivity after the arguments have been validated.
:::

:::readable MojoGrimoire.Check.checkStmt_directCall
A valid call on a line of its own includes a valid call expression. When its arguments are plain expressions, the statement keeps the same variables and preserves reachability.
:::

:::readable MojoGrimoire.Check.findStruct_table MojoGrimoire.Check.findCallee_direct
A field path uses the struct declaration found first by name. When an ordinary function is found by name, that function is the target of the call.
:::

```pins
MojoGrimoire.Check.locationArgs_prepend 859291857780872880

MojoGrimoire.Check.locationArgs_selected 12869523874236432075

MojoGrimoire.Check.checkExclusive_direct 891605000290355346

MojoGrimoire.Check.directArguments_read 16757548762051430342

MojoGrimoire.Check.checkExprAs_arguments 14164135676070967053

MojoGrimoire.Check.locationArgs_direct 10966741210403702514

MojoGrimoire.Check.checkStmt_directCall 194869915373596336

MojoGrimoire.Check.findStruct_table 12442490134354487208

MojoGrimoire.Check.findCallee_direct 2896449357232803404
```
