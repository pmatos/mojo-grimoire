import VersoManual
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Validating the `mut` arguments of a call" =>

:::moduleDocs (fingerprint := "3797749525382035137")
:::

In a program of functions with `Int` and `Bool` parameters, the argument of a `mut` parameter is a variable, and it is the only argument passed as a location: an `Int` or a `Bool` passed `read` or `var` is copied. The exclusivity of the call's arguments compares these variables only, and holds only when they are pairwise distinct. Once its arguments are checked, the call records each of them as changed. No variable is a reference bound with `ref`, so recording a change invalidates nothing, and a whole variable checked before a change is still valid after it.

:::readable MojoGrimoire.Soundness.ScalarCheck.forIn_yield MojoGrimoire.Soundness.ScalarCheck.resolveScalar MojoGrimoire.Soundness.ScalarCheck.invalidates_var MojoGrimoire.Soundness.ScalarCheck.invalidatedBy_scalar (fingerprint := "7801231046858468448")
A loop whose every step yields the state it is given gives that state. A variable that is no reference is the one place it may be. A change of a place as a whole invalidates no whole variable, and, with no reference bound with `ref` in the frame, invalidates no reference.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.recordScalar MojoGrimoire.Soundness.ScalarCheck.changePlaceReads MojoGrimoire.Soundness.ScalarCheck.unchangedVar (fingerprint := "7602715025331455277")
Recording a change of a scalar variable appends its shape to the recorded changes and changes nothing else, so it only reads the frame. A variable is never found changed since it was checked, however many changes were recorded.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.requireMutableReads MojoGrimoire.Soundness.ScalarCheck.subscriptsReads MojoGrimoire.Soundness.ScalarCheck.rejectIntElem_var (fingerprint := "3810944029613173882")
Requiring that a place may change, and asking whether it may be changed through, only read the frame. A variable passed to a `mut` parameter goes through no element of an `Int`.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarLocOf MojoGrimoire.Soundness.ScalarCheck.scalarLocOfGet (fingerprint := "17765498302527550299")
In a program of the fragment of list locals, a scalar expression that is no place, none of whose calls runs code of a struct, is located nowhere, or, for a call that a local hides, nowhere that may be changed through, whatever the state it is located from.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.mutLoc MojoGrimoire.Soundness.ScalarCheck.scalarLocationArgs (fingerprint := "2219400103191990734")
*Definition: the location of a variable passed `mut`.* It is passed `mut`, as the variable itself, of the variable's own shape. The arguments, none of whose calls runs code of a struct, of a call to a function with scalar parameters that are passed as locations are exactly the variables passed `mut`, in order.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.exclusiveGo MojoGrimoire.Soundness.ScalarCheck.exclusiveMut (fingerprint := "775843855504043302")
The check of exclusivity, of variables passed `mut` after some already seen, succeeds only when they are pairwise distinct and none of them was seen. So the check of the variables passed `mut` succeeds only when they are pairwise distinct.
:::

:::readable MojoGrimoire.Soundness.ScalarCheck.scalarChangedArgs (fingerprint := "15172306377333190293")
The places that a call to a function with scalar parameters, with arguments none of whose calls runs code of a struct, changes are the variables passed `mut`, in order.
:::
