import VersoManual
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the `mut` arguments of a call" =>

:::moduleDocs
:::

In a program of the fragment of struct parameters, the argument of a `mut` parameter is a variable, and it is the only place passed as a location: an `Int` or a `Bool` passed `read` or `var` is copied, and a struct parameter takes a construction, which is located nowhere. A variable is passed as the variable it reaches: itself, or, for a reference whose only origin is a whole variable, that variable. Once its arguments are checked, the call records each of them as changed, on the variable it reaches. Every reference bound with `ref` points into a whole variable, so recording a change of a variable invalidates nothing.

:::readable MojoGrimoire.Soundness.VarShape.aliasOf
Among variables that each are no reference or a reference into one whole variable, one that is not known to be no reference is a reference into a whole variable.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.resolveScalar
A variable that is no reference bound with `ref` is the one place it may be.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recordScalar MojoGrimoire.Soundness.ScalarCheck.changePlaceReads MojoGrimoire.Soundness.ScalarCheck.changeVarReads
Recording a change of a scalar variable that is no reference, when every reference bound with `ref` points into a whole variable, appends its shape to the recorded changes and changes nothing else, so it only reads the frame. Recording a change of any variable, a reference included, also only reads the frame when every variable is no reference or a reference into one whole variable; the change of a reference is recorded on the variable it points into.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.requireMutableReads
Requiring that a place may change only reads the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.intElemBoolReads MojoGrimoire.Soundness.ScalarCheck.ofReadOnly MojoGrimoire.Soundness.ScalarCheck.recheckIntElemArgsReads
A read-only check reads the frame. So does deciding whether a place is the
element of an `Int`, and rejecting an element whose `Int` a change of the
call's arguments invalidated: the rejection runs over the arguments by
its steps (`Check.recheckIntElemArgs`), each reading the element test of a
place argument and requiring its `Int` unchanged, and the empty cases read
nothing.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarLocOf MojoGrimoire.Soundness.ScalarCheck.scalarLocOfGet
In a program of the fragment of struct parameters, an argument that is no place, a construction included, is located nowhere, or, for a call that a local hides, nowhere that may be changed through, whatever the state it is located from.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.mutLoc MojoGrimoire.Soundness.ScalarCheck.PassedShapes MojoGrimoire.Soundness.ScalarCheck.PassedShapes.tail MojoGrimoire.Soundness.ScalarCheck.PassedShapes.head MojoGrimoire.Soundness.ScalarCheck.nonPlaceLoc MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs
*Definition: the location of a variable passed `mut`.* It is passed `mut`, as the variable it reaches, of that variable's whole shape. Arguments are where their parameters take them when each `mut` parameter is passed a variable and no struct parameter is passed a place; so are the arguments after the first, and the first itself. An argument that is no place adds no location. When the arguments of a call are where their parameters take them, and every variable is no reference or a reference into one whole variable, those passed as locations are exactly the variables passed `mut`, in order, each located at the variable it reaches.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs
When the arguments of a call are where their parameters take them, the places that the call changes are the variables passed `mut`, in order.
:::

```pins
MojoGrimoire.Soundness.VarShape.aliasOf 9886456711351451415

MojoGrimoire.Soundness.ScalarCheck.resolveScalar 3507848515445467416

MojoGrimoire.Soundness.ScalarCheck.recordScalar 16262562432710637083

MojoGrimoire.Soundness.ScalarCheck.changePlaceReads 18435420894156580080

MojoGrimoire.Soundness.ScalarCheck.changeVarReads 12178811673581113068

MojoGrimoire.Soundness.ScalarCheck.requireMutableReads 14299282281667129884

MojoGrimoire.Soundness.ScalarCheck.intElemBoolReads 18289056463905879711

MojoGrimoire.Soundness.ScalarCheck.ofReadOnly 15544455852759369086

MojoGrimoire.Soundness.ScalarCheck.recheckIntElemArgsReads 12562851101510266579

MojoGrimoire.Soundness.ScalarCheck.scalarLocOf 5985750892632857876

MojoGrimoire.Soundness.ScalarCheck.scalarLocOfGet 11387309762374030421

MojoGrimoire.Soundness.ScalarCheck.mutLoc 16515720612296457763

MojoGrimoire.Soundness.ScalarCheck.PassedShapes 2507189481129372178

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.tail 96010291793860646

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.head 5774708191456694794

MojoGrimoire.Soundness.ScalarCheck.nonPlaceLoc 14750754555718743963

MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs 8441013854753528485

MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs 12395465667570812090
```
