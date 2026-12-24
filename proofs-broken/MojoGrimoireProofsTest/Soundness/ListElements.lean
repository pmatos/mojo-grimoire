import MojoGrimoire.Interp.Run
import MojoGrimoire.Core.Source
import MojoGrimoireProofsTest.Soundness.Fragments

/-!
Programs that read and change the elements of list locals, the second
version of the fragment of list locals, `ListFunctions.v2`, which
`ListFunctions` now is. Each covered program is outside the first
version, `ListFunctions.v1`, inside `ListFunctions.v2`, source syntax,
accepted and its own elaboration. The outputs are the reference
compiler's (1.3.0.dev2026111905); where a run stops at an index out of
bounds, the compiler's stops there too, after the same output. A negative
constant index, an index that is no initialized `Int`, a list used before
it has a value and an element of the wrong type are rejected, as the
compiler rejects them. An element passed `mut`, and `pop` inside an
operand, are outside the fragment.
-/

namespace MojoGrimoireTest.Soundness.ListElements

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness MojoGrimoireTest.Soundness.Fragments

-- Each of these programs is in the fragment, and rejected.
#guard inFragment "ListFunctions.v2" negativeConstant
#guard inFragment "ListFunctions.v2" negativeInCallee
#guard inFragment "ListFunctions.v2" negativeAssign
#guard inFragment "ListFunctions.v2" boolIndex
#guard inFragment "ListFunctions.v2" uninitIndex
#guard inFragment "ListFunctions.v2" uninitList
#guard inFragment "ListFunctions.v2" appendMisfit
#guard inFragment "ListFunctions.v2" popMisfit

-- A list used on a path where it has no value, and a value of the wrong
-- type, are rejected.
#guard inFragment "ListFunctions.v2" assignUninitList
#guard inFragment "ListFunctions.v2" assignedInOneBranch
#guard inFragment "ListFunctions.v2" assignedInLoop
#guard inFragment "ListFunctions.v2" wrongElementType
#guard inFragment "ListFunctions.v2" wrongLiteralType
#guard (rejection wrongLiteralType).any (· matches .noMatchingInit _)

-- An element passed `mut`, and `pop` inside an operand or an argument,
-- are accepted and run, but are outside the fragment.
#guard !inFragment "ListFunctions.v2" passedMut
#guard !inFragment "ListFunctions.v2" popInOperand
#guard !inFragment "ListFunctions.v2" popInArgument

end MojoGrimoireTest.Soundness.ListElements
