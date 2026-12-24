import MojoGrimoire.Check.Elaboration
import MojoGrimoireProofs.Soundness.StructFunctionsV1Proof
import MojoGrimoireProofsTest.Soundness.Fragments

/-!
Constructions and forwarded places passed to read-only struct parameters. The tests
exercise source acceptance and the single elaboration from the soundness
statement. Expected output and error classes come from the reference Mojo
compiler.
-/

namespace MojoGrimoireTest.Soundness.StructParams

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness MojoGrimoireTest.Soundness.Fragments

example (prog : Program) (h : StructFunctions.fieldwise prog) : OpFunctions prog :=
  (StructFunctions.fieldwise.included prog h).ops

#guard inFragment "StructFunctions.fieldwise" badType
#guard inFragment "StructFunctions.fieldwise" immutableField
#guard inFragment "StructFunctions" badType
#guard inFragment "StructFunctions" immutableField

-- The registry exposes both new forms by name.
#guard inFragment "StructFunctions" forwardBorrow
#guard inFragment "StructFunctions" userInitializer
#guard !inFragment "StructFunctions" localInitializer
#guard inFragment "StructFunctions.v1" forwardBorrow
#guard inFragment "StructFunctions.v1" userInitializer
#guard added recursiveMutable
#guard added borrowedRecursion
#guard added borrowedReplacement
#guard added nestedBorrow
#guard shared wrongRoot

-- A bad argument type or an exclusive-access conflict belongs to
-- validation. A mutable struct parameter is outside the syntax.
#guard inFragment "StructFunctions.v1" wrongRoot
#guard inFragment "StructFunctions.v1" repeatedInitializer
#guard inFragment "StructFunctions.v1" repeatedMutable
#guard !inFragment "StructFunctions.v1" mutableBorrow

#guard !inFragment "StructFunctions.v1" receiverBorrow
#guard !inFragment "StructFunctions.v1" indexedInitializer
#guard !inFragment "StructFunctions.v1" localInitializer
#guard !inFragment "StructFunctions.v1" registerPassable
#guard !inFragment "StructFunctions.v1" listFromField

end MojoGrimoireTest.Soundness.StructParams
