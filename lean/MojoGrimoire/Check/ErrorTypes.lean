import MojoGrimoire.Check.Env

/-!
The type of the errors that a function raises (#1918).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of the errors of the function `fd`: that of the library when it
names none, also where the program has a struct `Error` of its own. -/
def raisedTy (prog : Program) (fd : FunDecl) : Ty :=
  if fd.raises == .plain then errorTy prog else fd.error

/-- The type of an error as the checker and a run record it: `t`, by a name of its
own for the library's `Error`. -/
def errorKind (prog : Program) (t : Ty) : Ty :=
  if t == errorTy prog then builtinErrorType else t

/-- The type of errors that the function `fd` names when it is none. -/
def invalidError? (prog : Program) (fd : FunDecl) : Option Ty :=
  match fd.raises with
  | .error t => if t == .noneType || t == neverType || validTy prog t then none else some t
  | _ => none

end MojoGrimoire.Check
