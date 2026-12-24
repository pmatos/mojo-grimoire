import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Core.SystemCall

/-!
Calls of the system that a program makes with the instruction for them,
`inlined_assembly["syscall", R, constraints=C](n, …)` (#1907).

Text in the language of the machine has no meaning here, but for this one
instruction. `C` says which register each argument goes to, and the system
reads them there: which call it is, and what it is about
(`MojoGrimoire.Core.SystemCall`). So the function gets a body that hands its
arguments to the system.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text that the name `x` has among `names`, if it is a text. -/
def knownText? (names : List (Name × Meaning)) (x : Name) : Option String :=
  match names.lookup x with
  | some (.value (.str s) _) | some (.value (.call "String" [.str s]) _) => some s
  | _ => none

/-- The body of the function `fd`, one of `inlined_assembly` whose parameters
in brackets have the values `names`, when it is a call of the system. -/
def systemCallBody? (fd : FunDecl) (names : List (Name × Meaning)) : Option (List Stmt) := do
  guard (knownText? names "asm" == some "syscall")
  guard (names.lookup "has_side_effect" matches some (.value (.bool true) _))
  let some (.type result) := names.lookup "ResultType" | none
  let inputs ← systemInputs? (result != .noneType) (← knownText? names "constraints")
  guard (inputs.length == fd.params.length)
  let args := fd.params.map fun p => .place (.var p.name)
  let call : Expr := .callValue (.fn .nil fd.result .abiC) (.funRef (foreignName (systemCallName inputs))) args
  pure (if result == .noneType then [.expr call] else [.ret (some call)])

end MojoGrimoire.Comptime
