import MojoGrimoire.Check.Places

/-!
How a function holds each of its parameters on entry: the convention of a
parameter, and the parts of it that are uninitialized when the body starts.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How a function holds a parameter of convention `c`, and which of its
parts are uninitialized on entry: a parameter of convention `out`, the
`self` of `__init__` or the result of a function, is constructing and
holds no value, since the body fills a fresh cell; every other parameter
is wholly initialized. -/
def paramState (prm : Param) : VarState :=
  match prm.conv with
  | .read => ⟨prm.name, prm.ty, .readOnly, [], [], [[]], [], []⟩
  | .ref => ⟨prm.name, prm.ty, .refParam, [], [], [[]], [], []⟩
  | .mutable => ⟨prm.name, prm.ty, .mutable, [], [], [[]], [], []⟩
  | .owned => ⟨prm.name, prm.ty, .owned, [], [], [[]], [], []⟩
  | .out => ⟨prm.name, prm.ty, .constructing, [[]], [], [], [], []⟩
  | .deinit => ⟨prm.name, prm.ty, .dying, [], [], [[]], [], []⟩

end MojoGrimoire.Check
