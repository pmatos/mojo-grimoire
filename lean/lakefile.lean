import Lake
open Lake DSL

/-
The Lean model of Mojo: the semantics, its tests, and the check that every
declaration is trusted. Its one dependency is Plausible (ADR-2026-11-15-1905). Build it
with `scripts/build-lean.sh`, which applies the build's guards. Module and
declaration docs are written in Verso markup, so that the spec document in
`docs/spec/` renders them (ADR-2026-11-15-2030). TOML cannot set both doc
options below, because one name extends the other.
-/
/-- Lean's QuickCheck, for the generators of programs and the property
tests: the one dependency, at the tag of the pinned Lean release
(ADR-2026-11-15-1905, ruled on 2026-11-26 in #294). -/
require plausible from git "https://github.com/leanprover-community/plausible" @ "v4.36.0"

package «mojo-grimoire» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`doc.verso, true⟩,
    ⟨`doc.verso.suggestions, false⟩
  ]

/-- The model of Mojo: every module under `MojoGrimoire/`, found by its
path, so that no list names them (#525). -/
@[default_target]
lean_lib MojoGrimoire where
  globs := #[.submodules `MojoGrimoire]

/-- The interpreter as a command: `mojo-grimoire FILE.mojo` runs a file, and
`mojo-grimoire generate …` and `mojo-grimoire shrink …` run the generator
(#500). It is a default target, so every build links it. -/
@[default_target]
lean_exe «mojo-grimoire» where
  root := `MojoGrimoireCli

/-- The executable's root module as a library, so that `MojoGrimoireTest`
can import it and Lake builds it first. -/
lean_lib MojoGrimoireCli

/-- The Lean tests, every module under `MojoGrimoireTest/`: building them
runs their checks. -/
@[default_target]
lean_lib MojoGrimoireTest where
  globs := #[.submodules `MojoGrimoireTest]

/-- The programs of the suite and the sweep, `../tests`, which
`MojoGrimoireSuite` reads from the disk. Lake traces their text, so that
adding or changing one reruns its checks. -/
input_dir suitePrograms where
  path := "../tests"
  text := true
  filter := .extension "mojo"

/-- The checks that read the programs of `tests/`: the printer's round trip
(#499). A library of its own, so that only its one module reruns when a
program changes. -/
@[default_target]
lean_lib MojoGrimoireSuite where
  needs := #[`@/suitePrograms]

/-- The generators of Mojo programs (#493), every module under
`MojoGrimoireGen/`: random programs written from the model's syntax, which
validation must accept and whose outcome execution predicts, so that they
test the model and the compiler. They are built on Plausible
(ADR-2026-11-15-1905) and live outside `MojoGrimoire`, so that the model
imports no dependency. -/
@[default_target]
lean_lib MojoGrimoireGen where
  globs := #[.submodules `MojoGrimoireGen]

/-- The paths of the package's `.lean` files, outside hidden directories such
as `.lake`, sorted, one per line. `#check_axioms` in `MojoGrimoireCheck` reads
the same list from the disk, and Lake would not see that read by itself. Only
the paths are traced, so adding, removing or renaming a file reruns the check,
and editing one does not rerun it by this trace. -/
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

/-- The check that every declaration of `lean/` is trusted and every source
file is built (ADR-2026-11-15-1906). It loads the compiled modules of the
other libraries itself, so it needs them built first, and the list of files,
so that a file that no library builds reruns it. -/
@[default_target]
lean_lib MojoGrimoireCheck where
  needs := #[`@/sourcePaths, `@/MojoGrimoire, `@/MojoGrimoireTest, `@/MojoGrimoireCli,
    `@/MojoGrimoireSuite, `@/MojoGrimoireGen]
