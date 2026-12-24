import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Quick.Functions
import MojoGrimoire.Check.Quick.Structs

/-!
The function that a call runs, as a run finds it: by the tables of the
program (`MojoGrimoire.Core.Index`), which also hold the parts of the names of
methods. The theorem lets the compiled code use `quickFindCallee` in place of
`findCallee`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `findCallee`, for a run. -/
def quickFindCallee (prog : Program) (f : Name) : Option FunDecl :=
  match findFun prog f with
  | some fd => some fd
  | none => match methodNamed prog f with
    | some (s, m, reflected) =>
      ((findStruct prog s).bind (findMethod · m)).map fun fd =>
        turnedDecl (calleeTurns f).1 (asCallee fd reflected)
    | none => none

@[csimp] theorem findCallee_eq_quickFindCallee : findCallee = quickFindCallee := by
  funext prog f
  unfold findCallee quickFindCallee
  rw [methodNamed_eq]
  cases findFun prog f <;> rcases calleeMethod f with _ | ⟨_, _, _⟩ <;> rfl

end MojoGrimoire.Check
