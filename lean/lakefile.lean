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

/-- The executable's root module as a library, so that the axiom check can
import it and Lake builds it first. -/
lean_lib MojoGrimoireCli

/-- The Lean tests, every module under `MojoGrimoireTest/`: building them
runs their checks. -/
@[default_target]
lean_lib MojoGrimoireTest where
  globs := #[.submodules `MojoGrimoireTest]

/-- The programs of the suite and the sweep, `../tests`, which
`suiteChecks` reads from the disk, with the cases files and
templates of those that share their setup. Lake traces their text, so that
adding or changing one reruns its checks. -/
input_dir suitePrograms where
  path := "../tests"
  text := true
  filter := .ofFn fun p => [".mojo", ".template", ".cases.json"].any fun e => p.toString.endsWith e

/-- The checks that read the programs of `tests/`: the printer's round trip
(#499) and the elaboration recheck (#38). The command `check-suite` of the
executable runs them. -/
lean_lib MojoGrimoireSuite

/-- Runs `mojo-grimoire check-suite` on the programs of `tests/`, compiled
code on every core. Lake traces the executable and the programs, so it runs
again when either changes, and a change to a program alone rebuilds no
module. The file it writes only marks a run that passed. -/
@[default_target]
target suiteChecks pkg : Unit := do
  let programs ← suitePrograms.fetch
  let exe ← «mojo-grimoire».fetch
  programs.bindM fun _ => exe.mapM fun exe => do
    buildFileUnlessUpToDate' (pkg.buildDir / "suite-checks-passed") (text := true) do
      proc { cmd := exe.toString, args := #["check-suite", (pkg.dir / ".." / "tests").toString] }
      IO.FS.writeFile (pkg.buildDir / "suite-checks-passed") "passed\n"

/-- The generators of Mojo programs (#493), on Plausible: every module under
`MojoGrimoireGen/`. -/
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

/-- The source of `MojoGrimoireCheckImports`: one import line for each module
that the libraries' globs name, other than the check and this module (#525).
It fails when an executable's root module is not one of them, or is built
from another file than that module's, since the check would not see the code
that the executable runs. The axiom check imports it, so it sees every
module of every library, and Lake builds each one first. It is a `prelude`, so that an import
of a module named `Init` is one of the package's. Its text is traced, so
adding, removing or renaming a module reruns the check. The file is rewritten
only when its text changes, since Lake also compares modification times. -/
target checkImports pkg : System.FilePath := Job.async do
  let own := [`MojoGrimoireCheck, `MojoGrimoireCheckImports]
  let some gen := pkg.leanLibs.find? (·.name == `MojoGrimoireCheckImports)
    |>.bind (·.rootModules[0]?)
    | error "the library MojoGrimoireCheckImports has no root module"
  let file := gen.leanFile
  let mut mods : Array String := #[]
  for lib in pkg.leanLibs do
    for mod in ← lib.getModuleArray do
      unless own.contains mod.name do
        mods := mods.push mod.name.toString
  for exe in pkg.leanExes do
    let same := (pkg.findModule? exe.config.root).any (·.leanFile == exe.root.leanFile)
    unless mods.contains exe.config.root.toString && same do
      error s!"the root {exe.config.root} of the executable {exe.name} is not the \
        same file as a library's module, so the axiom check would not see it"
  let text := "prelude\n" ++ String.join ((mods.qsort (· < ·)).toList.map (s!"import {·}\n"))
  createParentDirs file
  let old ← if ← file.pathExists then some <$> IO.FS.readFile file else pure none
  unless old == some text do
    IO.FS.writeFile file text
  addPureTrace text "the modules of the checked libraries"
  return file

/-- The module that `checkImports` writes. Lake runs that target before it
reads the module's source only when it builds the module as an import, so
it is built through `MojoGrimoireCheck` and is not a target of its own. The
axiom check names it as a root, so a module under `.lake/gen` that some
module imports is checked like the rest. -/
lean_lib MojoGrimoireCheckImports where
  srcDir := ".lake/gen"
  needs := #[`@/checkImports]

/-- The check that every declaration of `lean/` is trusted and every source
file is imported (ADR-2026-11-15-1906). It is a library of its own so that
only its one module reruns when the list of files changes. -/
@[default_target]
lean_lib MojoGrimoireCheck where
  needs := #[`@/sourcePaths]
