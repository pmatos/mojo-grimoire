import VersoManual
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the `mut` arguments of a call" =>

:::moduleDocs
:::

In a program of the fragment of struct parameters, the argument of a `mut` parameter is a variable, and it is the only place passed as a location: an `Int` or a `Bool` passed `read` or `var` is copied, and a struct parameter takes a construction, which is located nowhere. The exclusivity of the call's arguments compares these variables only, and holds only when they are pairwise distinct. Once its arguments are checked, the call records each of them as changed. Every reference bound with `ref` points into a whole variable, so recording a change of a variable invalidates nothing.

:::readable MojoGrimoire.Soundness.ScalarCheck.forIn_yield MojoGrimoire.Soundness.ScalarCheck.PlainVar MojoGrimoire.Soundness.ScalarCheck.resolveScalar
A loop whose every step yields the state it is given gives that state. A variable that is no reference bound with `ref` is the one place it may be.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recordScalar MojoGrimoire.Soundness.ScalarCheck.changePlaceReads
Recording a change of a scalar variable that is no reference, when every reference bound with `ref` points into a whole variable, appends its shape to the recorded changes and changes nothing else, so it only reads the frame.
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
*Definition: the location of a variable passed `mut`.* It is passed `mut`, as the variable itself, of the variable's own shape. Arguments are where their parameters take them when each `mut` parameter is passed a variable and no struct parameter is passed a place; so are the arguments after the first, and the first itself. An argument that is no place adds no location. When the arguments of a call are where their parameters take them, and no variable passed `mut` is a reference bound with `ref`, those passed as locations are exactly the variables passed `mut`, in order.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.exclusiveGo MojoGrimoire.Soundness.ScalarCheck.exclusiveMut
The check of exclusivity, of variables passed `mut` after some already seen, succeeds only when they are pairwise distinct and none of them was seen. So the check of the variables passed `mut` succeeds only when they are pairwise distinct.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs
When the arguments of a call are where their parameters take them, the places that the call changes are the variables passed `mut`, in order.
:::

```pins
MojoGrimoire.Soundness.ScalarCheck.forIn_yield 4870783237064728329

MojoGrimoire.Soundness.ScalarCheck.PlainVar 6602381828651944969

MojoGrimoire.Soundness.ScalarCheck.resolveScalar 3507848515445467416

MojoGrimoire.Soundness.ScalarCheck.recordScalar 1255270834530731149

MojoGrimoire.Soundness.ScalarCheck.changePlaceReads 18435420894156580080

MojoGrimoire.Soundness.ScalarCheck.requireMutableReads 14299282281667129884

MojoGrimoire.Soundness.ScalarCheck.intElemBoolReads 18289056463905879711

MojoGrimoire.Soundness.ScalarCheck.ofReadOnly 15544455852759369086

MojoGrimoire.Soundness.ScalarCheck.recheckIntElemArgsReads 12562851101510266579

MojoGrimoire.Soundness.ScalarCheck.scalarLocOf 5985750892632857876

MojoGrimoire.Soundness.ScalarCheck.scalarLocOfGet 11387309762374030421

MojoGrimoire.Soundness.ScalarCheck.mutLoc 7525282325639409603

MojoGrimoire.Soundness.ScalarCheck.PassedShapes 2507189481129372178

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.tail 96010291793860646

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.head 5774708191456694794

MojoGrimoire.Soundness.ScalarCheck.nonPlaceLoc 14750754555718743963

MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs 14956112868760127795

MojoGrimoire.Soundness.ScalarCheck.exclusiveGo 6706009268351817472

MojoGrimoire.Soundness.ScalarCheck.exclusiveMut 6490984036732174909

MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs 12395465667570812090
```
