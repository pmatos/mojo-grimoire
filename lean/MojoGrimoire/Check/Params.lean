import MojoGrimoire.Check.Places

/-!
How a function holds each of its parameters on entry: the convention of a
parameter, and the parts of it that are uninitialized when the body starts.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The default parameter record. An `out` parameter starts constructing
a fresh value and every other convention starts wholly initialized.
The receiver-specific rules for `out self` are in `bodyStates`. -/
def paramState (prm : Param) : VarState :=
  match prm.conv with
  | .read => ⟨prm.name, prm.ty, .readOnly, [], [], [[]], [], []⟩
  | .ref => ⟨prm.name, prm.ty, .refParam, [], [], [[]], [], []⟩
  | .mutable => ⟨prm.name, prm.ty, .mutable, [], [], [[]], [], []⟩
  | .owned => ⟨prm.name, prm.ty, .owned, [], [], [[]], [], []⟩
  | .out => ⟨prm.name, prm.ty, .constructing, [[]], [], [], [], []⟩
  | .deinit => ⟨prm.name, prm.ty, .dying, [], [], [[]], [], []⟩

end MojoGrimoire.Check
