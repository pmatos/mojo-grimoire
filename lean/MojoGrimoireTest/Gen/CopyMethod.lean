import Lean.Elab.Command
import MojoGrimoire.Check.Elaboration
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Variants

/-!
The text of a built-in list copy parses as `Expr.copy`. To exercise its
method spelling, generate the same programs and change one inferred
list-copy initializer at a time, independently of the round-trip checks.
-/

namespace MojoGrimoireTest.Gen.CopyMethod

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoireGen

private def copyMethods (body : List Stmt) : List (List Stmt) :=
  (List.range body.length).filterMap fun i => match body[i]? with
    | some (Stmt.decl x ty@(.list _) (some (.copy p))) =>
      some (body.set i (.decl x ty (some (.method p "copy" []))))
    | _ => none

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let cases := (List.range 200).flatMap fun seed =>
    match runG Full.genProgram seed with
    | none => []
    | some raw =>
      let p := inferRaw raw
      (Variants.programEdits copyMethods p).map fun variant => (seed, p, variant)
  if cases.isEmpty then throwError "no generated program has a list copy"
  for (seed, p, variant) in cases do
    let valid := (SourceProgram.ofCore? variant).any fun source =>
      match checkSource source with
      | .error _ => false
      | .ok ir => (checkElaborated ir).isOk && runMain ir.core genFuel == run p genFuel
    unless valid do
      throwError m!"seed {seed}: the method spelling changes a generated list copy\n{variant.print}"

end MojoGrimoireTest.Gen.CopyMethod
