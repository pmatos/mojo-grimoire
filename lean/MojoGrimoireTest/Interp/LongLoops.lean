import Lean.Compiler.IR.CompilerM
import Lean.Compiler.IR.EmitUtil
import MojoGrimoire.Interp.Run

/-!
A loop keeps nothing on the native stack for an iteration that has ended, so
the number of its iterations has no bound but the fuel. `execWhile` runs every
`while` and `for`, and the next test must take the place of the one before.
This reads the compiled form of `execWhile`: a run long enough to fill the
stack would take a minute.
-/

namespace MojoGrimoireTest.Interp.LongLoops

open Lean IR MojoGrimoire.Interp

/-- How a function calls itself: as its last step, before another step, or as
a value to be called later. -/
private inductive Again
  | last
  | before
  | later
  deriving BEq, Repr

/-- How the code `b` calls `f`, down to `fuel` steps. -/
private def again (f : Name) (fuel : Nat) (b : FnBody) : List Again :=
  match fuel with
  | 0 => [.before]
  | n + 1 =>
    if isTailCallTo f b then [.last] else
    match b with
    | .case _ _ _ cs => cs.toList.flatMap fun c => again f n c.body
    | .jdecl _ _ v b => again f n v ++ again f n b
    | .vdecl _ _ (.fap g _) b => (if g == f then [.before] else []) ++ again f n b
    | .vdecl _ _ (.pap g _) b =>
      (if g == f || g == f.str "_boxed" then [.later] else []) ++ again f n b
    | b => if b.isTerminal then [] else again f n b.body

run_meta do
  let f := ``execWhile
  let some (.fdecl (body := b) ..) := findEnvDecl (← getEnv) f | throwError "{f} is not compiled"
  let found := again f 10000 b
  unless found.contains .last && found.all (· == .last) do
    throwError "{f} calls itself in these ways: {repr found}"

end MojoGrimoireTest.Interp.LongLoops
