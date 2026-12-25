import MojoGrimoire.Check.Elaboration
import MojoGrimoireGen.Full.Program
import MojoGrimoireGen.Variants

/-!
The text of a built-in list copy parses as `Expr.copy`. To exercise its
method spelling, generate the same programs and change one inferred
list-copy initializer at a time, independently of the round-trip checks.
-/

namespace MojoGrimoireSuite.CopyMethods

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoireGen

/-- The seeds that every build checks. -/
def seeds : List Nat := List.range 200

/-- The body with the method spelling for one list copy, once for each of
its declarations that has one. -/
def copyMethods (body : List Stmt) : List (List Stmt) :=
  (List.range body.length).filterMap fun i => match body[i]? with
    | some (Stmt.decl x ty@(.list _) (some (.copy p))) =>
      some (body.set i (.decl x ty (some (.method p "copy" []))))
    | _ => none

/-- The programs of `seed` with a copy spelled as a method, each with
whether it is accepted, before and after elaboration, and runs as the
generated program does. -/
def checked (seed : Nat) : List (Bool × Program) :=
  match runG Full.genProgram seed with
  | none => []
  | some raw =>
    let p := typed raw
    match Variants.programEdits copyMethods p with
    | [] => []
    | variants =>
      let expected := run p genFuel
      variants.map fun variant =>
        let valid := (SourceProgram.ofCore? variant).any fun source =>
          match checkSource source with
          | .error _ => false
          | .ok ir => (checkElaborated ir).isOk && runMain ir.core genFuel == expected
        (valid, variant)

/-- Checks the method spelling, and fails with each program that it
changes, or when no program has a list copy. -/
def check : IO Unit := do
  let checked := (seeds.map fun seed => Task.spawn fun _ => (checked seed).map (seed, ·)).flatMap Task.get
  if checked.isEmpty then
    throw (IO.userError "no generated program has a list copy")
  let wrong := checked.filter (!·.2.1)
  unless wrong.isEmpty do
    throw (IO.userError (s!"the method spelling changes {wrong.length} generated list copies:\n" ++
      "\n".intercalate (wrong.map fun (seed, _, variant) => s!"seed {seed}:\n{variant.print}")))

end MojoGrimoireSuite.CopyMethods
