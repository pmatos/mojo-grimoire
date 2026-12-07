import VersoManual
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the `mut` arguments of a call" =>

:::moduleDocs (fingerprint := "8636994661476810587")
:::

In a program of the fragment of struct parameters, the argument of a `mut` parameter is a variable, and it is the only place passed as a location: an `Int` or a `Bool` passed `read` or `var` is copied, and a struct parameter takes a construction, which is located nowhere. The exclusivity of the call's arguments compares these variables only, and holds only when they are pairwise distinct. Once its arguments are checked, the call records each of them as changed. No variable is a reference bound with `ref`, so recording a change invalidates nothing.

:::readable MojoGrimoire.Soundness.ScalarCheck.forIn_yield MojoGrimoire.Soundness.ScalarCheck.resolveScalar MojoGrimoire.Soundness.ScalarCheck.invalidatedBy_scalar (fingerprint := "2283082965848351481")
A loop whose every step yields the state it is given gives that state. A variable that is no reference is the one place it may be. With no reference bound with `ref` in the frame, a change of a place as a whole invalidates no reference.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recordScalar MojoGrimoire.Soundness.ScalarCheck.changePlaceReads (fingerprint := "6675711353960530146")
Recording a change of a scalar variable appends its shape to the recorded changes and changes nothing else, so it only reads the frame.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.requireMutableReads MojoGrimoire.Soundness.ScalarCheck.rejectIntElem_var (fingerprint := "17337885880515406301")
Requiring that a place may change only reads the frame. A variable passed to a `mut` parameter goes through no element of an `Int`.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarLocOf MojoGrimoire.Soundness.ScalarCheck.scalarLocOfGet (fingerprint := "14580055101788181803")
In a program of the fragment of struct parameters, an argument that is no place, a construction included, is located nowhere, or, for a call that a local hides, nowhere that may be changed through, whatever the state it is located from.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.mutLoc MojoGrimoire.Soundness.ScalarCheck.PassedShapes MojoGrimoire.Soundness.ScalarCheck.PassedShapes.tail MojoGrimoire.Soundness.ScalarCheck.PassedShapes.head MojoGrimoire.Soundness.ScalarCheck.nonPlaceLoc MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs (fingerprint := "17344623057729267085")
*Definition: the location of a variable passed `mut`.* It is passed `mut`, as the variable itself, of the variable's own shape. Arguments are where their parameters take them when each `mut` parameter is passed a variable and no struct parameter is passed a place; so are the arguments after the first, and the first itself. An argument that is no place adds no location. When the arguments of a call are where their parameters take them, those passed as locations are exactly the variables passed `mut`, in order.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.exclusiveGo MojoGrimoire.Soundness.ScalarCheck.exclusiveMut (fingerprint := "775843855504043302")
The check of exclusivity, of variables passed `mut` after some already seen, succeeds only when they are pairwise distinct and none of them was seen. So the check of the variables passed `mut` succeeds only when they are pairwise distinct.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs (fingerprint := "17422450448887160065")
When the arguments of a call are where their parameters take them, the places that the call changes are the variables passed `mut`, in order.
:::
