import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Print.Source
import MojoGrimoire.Soundness.Statement

/-!
What several checks of generated programs ask of a program.
-/

namespace MojoGrimoireSuite

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

/-- Whether `prog` keeps the elaboration recheck (#38), which the human ruled
on 2026-12-07 is tested, not proved (ADR-2026-12-07-0953): it is a source
program, and if `checkSource` accepts it, `checkElaborated` accepts the
elaboration that `checkSource` returns. A generated program is always a
source program, so one outside the source grammar fails. -/
def rechecks (prog : Program) : Bool :=
  match SourceProgram.ofCore? prog with
  | none => false
  | some src => match checkSource src with
    | .ok ir => (checkElaborated ir).isOk
    | .error _ => true

/-- Whether a program after inference is a `main` of the scalar fragment,
`ScalarMain` as a test. -/
def scalarMain (prog : Program) : Bool :=
  prog.structs.isEmpty && match prog.funs with
    | [fd] => fd.name == "main" && fd.params.isEmpty && fd.result == .noneType &&
      fd.origin.isNone && scalarBlock fd.body
    | _ => false

/-- A property to shrink for: the program prints a line that holds `-`. -/
def printsNegative (_ : Program) : Outcome → Bool
  | .finished out => out.any (·.contains '-')
  | _ => false

/-- The number of lines of the program's text: its size. -/
def size (prog : Program) : Nat := (prog.print.splitOn "\n").length

end MojoGrimoireSuite
