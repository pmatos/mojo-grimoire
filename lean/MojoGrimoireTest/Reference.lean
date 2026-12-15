import MojoGrimoire.Reference

/-! Tests of `MojoGrimoire.Reference`. -/

namespace MojoGrimoireTest

open MojoGrimoire

#guard referenceMojo == ⟨1, 4, 0, some 2026121305⟩

theorem referenceMojo_major : referenceMojo.major = 1 := rfl

end MojoGrimoireTest
