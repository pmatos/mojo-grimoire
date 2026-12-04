import MojoGrimoireTest.Axioms

/-!
The check that every declaration of `lean/` is trusted (ADR-2026-11-15-1906).
`#check_axioms` finds every source file of `lean/` on the disk and loads the
compiled module of each one, so no file lists the modules (#525). Its library
needs the other libraries built and the list of the package's `.lean` files,
so a new file reruns the check, even when every other module comes from a
warm build. Nothing may follow the check, since it would not see it.
-/

#check_axioms MojoGrimoire MojoGrimoireTest MojoGrimoireCli MojoGrimoireSuite MojoGrimoireGen
