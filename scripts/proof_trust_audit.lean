import MojoGrimoireCheckImports
import MojoGrimoireProofsCheckImports

/-!
A read-only audit of what the declarations of `lean/` and `proofs/` trust
(`docs/decisions/lean-model-trust.md`). It is not part of the build and
enforces nothing: `#check_axioms`, in `lean/MojoGrimoireCheck.lean` and
`proofs/MojoGrimoireProofsCheck.lean`, is the check that fails the builds
(ADR-2026-11-15-1906). Run it after `scripts/build-lean.sh` and
`scripts/build-proofs.sh`, from `proofs/`, whose Lake environment holds the
modules of both packages:

    lake env lean ../scripts/proof_trust_audit.lean

It needs both imports: `MojoGrimoireCheckImports` imports every module of
`lean/`, and `MojoGrimoireProofsCheckImports` every module of `proofs/`, but
of `lean/` only what those use. While `proofs/` does not build, delete the
second import and run the script from `lean/`: it then reports the headline
results of `proofs/` as not found.

It asks `Lean.collectAxioms` for the axioms of each declaration whose module
is under one of the two packages' roots, and prints:

* how many theorems and definitions use only Lean's three standard axioms,
  how many use none, and how many use `Classical.choice`;
* each declaration that depends on `sorryAx`, on an axiom that native
  evaluation adds, or on any other axiom, with its file and line;
* each declaration that is `unsafe` or `partial`, or `implemented_by` or
  `extern`, which the build bans;
* the axioms of the headline results listed in `headline` below.
-/

open Lean Elab Command

namespace ProofTrustAudit

/-- The module roots of `lean/`, as its axiom check names them. -/
def leanRoots : List Name :=
  [`MojoGrimoire, `MojoGrimoireTest, `MojoGrimoireCli, `MojoGrimoireSuite, `MojoGrimoireGen]

/-- The module roots of `proofs/`. -/
def proofsRoots : List Name := [`MojoGrimoireProofs, `MojoGrimoireProofsTest]

/-- The module roots of both packages. -/
def roots : List Name := leanRoots ++ proofsRoots

/-- Lean's three standard axioms. -/
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms that mark a hole or trust in compiled code. Lean 4.36 has no
`Lean.ofReduceBool`, `Lean.ofReduceNat` or `Lean.trustCompiler`: native
evaluation adds an axiom of its own, `D._native.native_decide.ax_…`, for each
use in a declaration `D` (`isNative`). The old names are still listed, by
plain name, for an older Lean. -/
def flagged : List Name :=
  [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Whether `ax` is an axiom that native evaluation added. -/
def isNative (ax : Name) : Bool :=
  ax.components.contains `_native

/-- The headline results: the theorems in the first item of the section
"Pinned statements" of `docs/decisions/lean-model-trust.md`. -/
def headline : List Name := [
  `MojoGrimoire.Soundness.soundScalarMain,
  `MojoGrimoire.Soundness.soundScalarFunctions,
  `MojoGrimoire.Soundness.soundListFunctions,
  `MojoGrimoire.Soundness.soundListFunctionsV2,
  `MojoGrimoire.Soundness.soundStructFunctions,
  `MojoGrimoire.Soundness.soundStructFunctionsV1,
  `MojoGrimoire.Soundness.soundEmptyMain,
  `MojoGrimoire.Soundness.soundOnSource_iff,
  `MojoGrimoire.Soundness.run_of_accepted,
  `MojoGrimoire.Soundness.SoundOn.run,
  `MojoGrimoire.Elab.stripProgram_elaborateSource,
  `MojoGrimoire.Check.checkElaborated_of_fixed]

/-- The module that declares `n`, when it is one of the two packages'. -/
def ownModule? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod ← env.header.moduleNames[idx.toNat]?
  if roots.contains mod.getRoot then some mod else none

/-- `file:line` of `n`, with the path from the repository's root. -/
def location (env : Environment) (mod n : Name) : CommandElabM String := do
  let package := if proofsRoots.contains mod.getRoot then "proofs/" else "lean/"
  let path := package ++ "/".intercalate (mod.components.map (·.toString)) ++ ".lean"
  let line := match ← findDeclarationRanges? n with
    | some r => toString r.selectionRange.pos.line
    | none => "?"
  let _ := env
  return s!"{path}:{line}"

/-- Every declaration found, with what it trusts. -/
structure Row where
  name : Name
  module : Name
  kind : String
  axioms : Array Name
  user : Bool

end ProofTrustAudit

open ProofTrustAudit in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut rows : Array Row := #[]
  let mut banned : Array (Name × Name × String) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some mod := ownModule? env n | continue
    let kind := match ci with
      | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"
      | .quotInfo _ => "quot" | _ => if ci.isTheorem then "theorem" else "other"
    if ci.isUnsafe then banned := banned.push (n, mod, "unsafe")
    if ci.isPartial then banned := banned.push (n, mod, "partial")
    if (Compiler.getImplementedBy? env n).isSome then
      banned := banned.push (n, mod, "implemented_by")
    if isExtern env n then banned := banned.push (n, mod, "extern")
    let axs ← liftCoreM (collectAxioms n)
    rows := rows.push { name := n, module := mod, kind, axioms := axs,
                        user := !n.isInternalDetail }
  let count (p : Row → Bool) := (rows.filter p).size
  let isTheorem (r : Row) := r.kind == "theorem"
  let isDefinition (r : Row) := r.kind == "def" || r.kind == "opaque"
  let clean (r : Row) := r.axioms.all standard.contains
  logInfo m!"declarations of lean/ and proofs/: {rows.size} \
    ({count isTheorem} theorems, {count isDefinition} definitions, \
    {count (fun r => r.kind == "axiom")} axioms)"
  for lib in roots do
    let mine (r : Row) := r.module.getRoot == lib
    logInfo m!"{lib}: {count (fun r => mine r && isTheorem r)} theorems \
      ({count (fun r => mine r && isTheorem r && r.user)} written by hand), \
      {count (fun r => mine r && isDefinition r)} definitions"
  logInfo m!"theorems using only propext, Classical.choice, Quot.sound: \
    {count (fun r => isTheorem r && clean r)} of {count isTheorem}; \
    no axiom at all: {count (fun r => isTheorem r && r.axioms.isEmpty)}; \
    Classical.choice: {count (fun r => isTheorem r && r.axioms.contains ``Classical.choice)}"
  logInfo m!"definitions using only the standard axioms: \
    {count (fun r => isDefinition r && clean r)} of {count isDefinition}"
  let bad := rows.filter (! clean ·)
  logInfo m!"declarations with any other axiom: {bad.size}"
  for ax in flagged do
    logInfo m!"  depending on {ax}: {count (fun r => r.axioms.contains ax)}"
  logInfo m!"  depending on a native-evaluation axiom: \
    {count (fun r => r.axioms.any isNative)}"
  for r in bad do
    let others := r.axioms.filter (! standard.contains ·)
    logInfo m!"  {r.kind} {r.name} at {← location env r.module r.name}: {others}"
  -- Lean generates two kinds that the axiom check accepts: the compiled
  -- `f._unsafe_rec` of a recursive definition, which is `partial`, and the
  -- `T.ctorIdx` implemented by the `unsafe` `T.ctorIdx._impl` (the exception
  -- of ADR-2026-11-15-1906). Anything else is reported one by one.
  let unsafeRec (n : Name) := n.components.getLast? == some `_unsafe_rec
  let ctorIdx (n : Name) := n.components.contains `ctorIdx
  let recs := banned.filter (fun (n, _, why) => why == "partial" && unsafeRec n)
  let idxs := banned.filter (fun (n, _, _) => ctorIdx n)
  let others := banned.filter (fun (n, _, why) => !(why == "partial" && unsafeRec n) && !ctorIdx n)
  logInfo m!"unsafe, partial, implemented_by or extern declarations: {banned.size}"
  logInfo m!"  compiled recursion `f._unsafe_rec`, generated by Lean: {recs.size}"
  logInfo m!"  `T.ctorIdx` and `T.ctorIdx._impl`, generated by Lean: {idxs.size}"
  logInfo m!"  any other: {others.size}"
  for (n, mod, why) in others do
    logInfo m!"    {n} ({why}) at {← location env mod n}"
  logInfo m!"headline results:"
  for n in headline do
    match rows.find? (·.name == n) with
    | some r => logInfo m!"  {n} at {← location env r.module n}: {", ".intercalate (r.axioms.toList.map toString)}"
    | none => logWarning m!"  {n}: not found"
