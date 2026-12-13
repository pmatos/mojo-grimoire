import Lake
open Lake DSL

/-
The proofs about the model of Mojo: the soundness proofs, the proofs about
the check of the explicit form and the lemmas they rest on, with their tests.
They are a package of their own, beside the model in `../lean`, so that a
change to the model never has to keep them building (ADR-2026-12-13-1321).
Pull requests and the merge queue do not build them; the nightly workflow
`proofs.yml` does, with `scripts/build-proofs.sh`, which applies the same
guards as `scripts/build-lean.sh`. Module docs are written in Verso markup,
as in the model.
-/

/-- The model, from the same checkout. Its one dependency, Plausible, comes
with it. -/
require «mojo-grimoire» from ".." / "lean"

package «mojo-grimoire-proofs» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`doc.verso, true⟩,
    ⟨`doc.verso.suggestions, false⟩
  ]

/-- The proofs: every module under `MojoGrimoireProofs/`. -/
@[default_target]
lean_lib MojoGrimoireProofs where
  globs := #[.submodules `MojoGrimoireProofs]

/-- The tests of the proofs, every module under `MojoGrimoireProofsTest/`:
building them runs their checks. -/
@[default_target]
lean_lib MojoGrimoireProofsTest where
  globs := #[.submodules `MojoGrimoireProofsTest]

/-- The paths of the package's `.lean` files, outside hidden directories,
sorted, one per line, as in the model's lakefile: `#check_axioms` reads the
same list from the disk. -/
target sourcePaths pkg : String := Job.async do
  let dir := pkg.dir
  let hidden (p : System.FilePath) := (p.fileName.getD "").startsWith "."
  let files ← dir.walkDir fun p => pure (p == dir || !hidden p)
  let depth := dir.components.length
  let paths := files.filter (·.extension == some "lean") |>.map fun file =>
    "/".intercalate (file.components.drop depth)
  let list := "\n".intercalate (paths.qsort (· < ·)).toList
  addPureTrace list "the paths of the Lean sources"
  return list

/-- The source of `MojoGrimoireProofsCheckImports`: one import line for each
module of this package's libraries, other than the check and this module,
and for `MojoGrimoireTest.Axioms`, which defines the check. It is a
`prelude`, and its text is traced, as in the model's lakefile. -/
target checkImports pkg : System.FilePath := Job.async do
  let own := [`MojoGrimoireProofsCheck, `MojoGrimoireProofsCheckImports]
  let some gen := pkg.leanLibs.find? (·.name == `MojoGrimoireProofsCheckImports)
    |>.bind (·.rootModules[0]?)
    | error "the library MojoGrimoireProofsCheckImports has no root module"
  let file := gen.leanFile
  let mut mods : Array String := #["MojoGrimoireTest.Axioms"]
  for lib in pkg.leanLibs do
    for mod in ← lib.getModuleArray do
      unless own.contains mod.name do
        mods := mods.push mod.name.toString
  let text := "prelude\n" ++ String.join ((mods.qsort (· < ·)).toList.map (s!"import {·}\n"))
  createParentDirs file
  let old ← if ← file.pathExists then some <$> IO.FS.readFile file else pure none
  unless old == some text do
    IO.FS.writeFile file text
  addPureTrace text "the modules of the checked libraries"
  return file

/-- The module that `checkImports` writes, built through
`MojoGrimoireProofsCheck`. -/
lean_lib MojoGrimoireProofsCheckImports where
  srcDir := ".lake/gen"
  needs := #[`@/checkImports]

/-- The check that every declaration of the proofs, and of the model they
import, is trusted, and that every source file here is imported
(ADR-2026-11-15-1906). -/
@[default_target]
lean_lib MojoGrimoireProofsCheck where
  needs := #[`@/sourcePaths]
