import MojoGrimoire.Check.Elaboration

/-!
The elaboration recheck that the property tests on generated programs
share (#38). The human ruled on 2026-12-07 that it is tested, not proved
(ADR-2026-12-07-0953): `checkElaborated` accepts what `checkSource`
returns for an accepted source program.
-/

namespace MojoGrimoireTest.Gen

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- Whether `prog` keeps the elaboration recheck: it is a source program,
and if `checkSource` accepts it, `checkElaborated` accepts the elaboration
that `checkSource` returns. A generated program is always a source
program, so one outside the source grammar fails. -/
def rechecks (prog : Program) : Bool :=
  match SourceProgram.ofCore? prog with
  | none => false
  | some src => match checkSource src with
    | .ok ir => (checkElaborated ir).isOk
    | .error _ => true

end MojoGrimoireTest.Gen
