import MojoGrimoireProofsCheckImports

/-!
The check that every declaration of the proofs and of the model is trusted
(ADR-2026-11-15-1906), as `MojoGrimoireCheck` in `../lean` does for the
model alone. `MojoGrimoireProofsCheckImports`, which the Lake target
`checkImports` writes, imports every module of this package's libraries and
`MojoGrimoireTest.Axioms`, which defines the check. Nothing may follow the
check, since it would not see it.
-/

#check_axioms MojoGrimoireProofs MojoGrimoireProofsTest MojoGrimoire MojoGrimoireGen MojoGrimoireTest
  MojoGrimoireProofsCheckImports
