import MojoGrimoireCheckImports

/-!
The check that every declaration of `lean/` is trusted (ADR-2026-11-15-1906).
`MojoGrimoireCheckImports`, which the Lake target `checkImports` writes,
imports every module of every library but this one and itself. The check names its root too,
so a module under its hidden source directory is checked if anything imports
it. The library needs the list of the package's `.lean` files, so a file that
nothing imports reruns the check, even when every other module comes from a
warm build. Nothing may follow the check, since it would not see it.
-/

#check_axioms MojoGrimoire MojoGrimoireTest MojoGrimoireCli MojoGrimoireSuite MojoGrimoireGen
  MojoGrimoireCheckImports
