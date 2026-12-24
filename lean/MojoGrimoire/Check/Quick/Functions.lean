import MojoGrimoire.Check.Members
import MojoGrimoire.Core.Quick.Lookup

/-!
The function of a name, as a run finds it: by the tables of the program
(`MojoGrimoire.Core.Index`) in place of a search. The theorem lets the
compiled code use `quickFindFun` in place of `findFun`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `findFun`, for a run. -/
def quickFindFun (prog : Program) (f : Name) : Option FunDecl :=
  match funNamed prog f with
  | some fd => some fd
  | none =>
    if !f.startsWith "#" then none else
      let (ts, g) := calleeTurns f
      (funNamed prog g).map (turnedDecl ts)

@[csimp] theorem findFun_eq_quickFindFun : findFun = quickFindFun := by
  funext prog f
  unfold findFun quickFindFun
  simp only [funNamed_eq]
  cases prog.funs.find? (·.name == f) <;> rfl

end MojoGrimoire.Check
