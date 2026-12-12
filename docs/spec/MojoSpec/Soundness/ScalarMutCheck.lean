import VersoManual
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the `mut` arguments of a call" =>

:::moduleDocs
:::

A `mut` parameter in this fragment takes a variable. Its location is
the whole variable it reaches, either itself or the origin of a reference
bound with `ref`. A `read` parameter may borrow a struct or one of its
fields. Such a borrow adds a location without recording a change.
Each change through a `mut` parameter is recorded on the variable the
argument reaches. Since each reference bound with `ref` points into a
whole variable, recording the change invalidates no reference.

:::readable MojoGrimoire.Soundness.CallShape MojoGrimoire.Soundness.CallVars MojoGrimoire.Soundness.LocalVars.calls MojoGrimoire.Soundness.CallShape.aliasOf
At a call, each binding is either a direct binding or a reference to one whole variable. Scalar locals meet this requirement. So does a direct binding for a receiver under construction. Without the local classification for struct parameters, each argument must be an ordinary operand of the fragment, with no forwarded borrows or fields passed directly to mutable parameters.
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
Each `mut` argument has the shape of the whole variable it reaches.
The requirement that each `mut` parameter receive a variable applies
separately to the first argument and to the remaining arguments.

An argument other than a place contributes no location. When each
reference has a single whole variable as its origin, the locations of
the `mut` arguments occur in argument order among all the locations
passed to the call. For example, if `f(x, p.inner, y)` passes `x` and
`y` by `mut` and borrows `p.inner`, the location of `x` precedes
that of `y` with the borrow between them.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs
When each `mut` argument is a variable, the places the call records as
changed are exactly those variables, in order. In the example these
are `x` and `y`.
:::

```pins
MojoGrimoire.Soundness.CallShape 17330716382525536138

MojoGrimoire.Soundness.CallVars 10334970390887426652

MojoGrimoire.Soundness.LocalVars.calls 10450780596868182943

MojoGrimoire.Soundness.CallShape.aliasOf 9814158738204339099

MojoGrimoire.Soundness.ScalarCheck.resolveScalar 3507848515445467416

MojoGrimoire.Soundness.ScalarCheck.recordScalar 12042965512654759858

MojoGrimoire.Soundness.ScalarCheck.changePlaceReads 18435420894156580080

MojoGrimoire.Soundness.ScalarCheck.changeVarReads 3001403102068443108

MojoGrimoire.Soundness.ScalarCheck.requireMutableReads 14299282281667129884

MojoGrimoire.Soundness.ScalarCheck.intElemBoolReads 18289056463905879711

MojoGrimoire.Soundness.ScalarCheck.ofReadOnly 15544455852759369086

MojoGrimoire.Soundness.ScalarCheck.recheckIntElemArgsReads 12562851101510266579

MojoGrimoire.Soundness.ScalarCheck.scalarLocOf 5985750892632857876

MojoGrimoire.Soundness.ScalarCheck.scalarLocOfGet 11387309762374030421

MojoGrimoire.Soundness.ScalarCheck.mutLoc 16515720612296457763

MojoGrimoire.Soundness.ScalarCheck.PassedShapes 6978459936005967542

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.tail 12865893191564635401

MojoGrimoire.Soundness.ScalarCheck.PassedShapes.head 14360890544095903865

MojoGrimoire.Soundness.ScalarCheck.nonPlaceLoc 14750754555718743963

MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs 16027065372952654839

MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs 5460959597376930080
```
