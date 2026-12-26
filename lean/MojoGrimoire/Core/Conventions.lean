import MojoGrimoire.Core.Decorator
import MojoGrimoire.Core.Program

/-!
The conventions of a function that its declaration computes, `abi(e)` (#1907).

The value of `e` is a `CallingConvention` that is known at compile time, and the
type of the function has it. Until then `e` stands among the
decorators of the function (`abiDecorator`).
-/

namespace MojoGrimoire.Core

/-- The type of the conventions, which the prelude has. -/
def conventionName : Name := "CallingConvention"

/-- The names of the conventions, by the text and the member of `CallingConvention`
that stand for each: whether they are those of C. -/
def conventionNames : List (String × Bool) := [("C", true), ("c", true), ("Mojo", false), ("mojo", false)]

/-- The `CallingConvention` that `text` names. -/
def conventionValue? (text : String) : Option Expr :=
  (conventionNames.lookup text).map fun c => .call conventionName [.int (if c then 1 else 0), .int 0]

/-- The program `prog` where each function and method whose `abi(…)` is computed has the
effect that `effect` gives for the one it declares and for what stands among its
decorators, and no such decorator. -/
def withConventions (effect : Raising → DecoratorArg → Raising) (prog : Program) : Program :=
  let computed (ds : List Decorator) : Option DecoratorArg :=
    (ds.find? (·.name == abiDecorator)).bind fun d => (d.args.getD []).head?
  if !prog.decorators.any (fun (_, ds) => (computed ds).isSome) then prog else
  let one (start : String) (fds : List FunDecl) : List FunDecl := fds.zipIdx.map fun (fd, i) =>
    let key := overloadName (start ++ fd.name) ((fds.take i).countP (·.name == fd.name))
    match (prog.decorators.lookup key).bind computed with
    | some a => { fd with raises := effect fd.raises a }
    | none => fd
  { prog with
    funs := one "" prog.funs
    structs := prog.structs.map fun sd => { sd with methods := one (sd.name ++ ".") sd.methods }
    decorators := prog.decorators.map fun (key, ds) => (key, ds.filter (·.name != abiDecorator)) }

end MojoGrimoire.Core
