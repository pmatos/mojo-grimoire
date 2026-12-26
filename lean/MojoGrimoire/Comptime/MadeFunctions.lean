import MojoGrimoire.Comptime.Evaluate
import MojoGrimoire.Parse.CallNames

/-!
Constants that hold values of structs.

The value of a constant is computed when the program is compiled, with what each of
its parts holds then. A use of the constant copies nothing and moves nothing: the
whole value is there at once. A list literal of the running program moves each of
its elements into the list, so a constant such as `[A(3)]` stands in the
program as a call of a function whose only step is to return that list, and in which no
value moves (`bodyProgram`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether making the constant `e` anew would move a value of a struct into a
place of the whole: one made from its fields (`madeMark`) stands inside it. -/
def holdsMade (e : Expr) : Bool :=
  let made := (Expr.callNames e).filter (· == madeMark)
  made.length > (if madeConstant e then 1 else 0)

/-- The constant `e` of the type `t` as the running program uses it: a call of a function that makes it
(`constantMaker`) when it holds values of structs and a struct of the program has a move
initializer, and otherwise `e`. -/
def settledConstant (e : Expr) (t : Ty) : M Expr := do
  let out := (← get).out
  unless out.structs.any (·.moveInit.isSome) && holdsMade e do return e
  let body := [Stmt.ret (some e)]
  if let some fd := out.funs.find? (fun fd => isConstantMaker fd.name && fd.body == body) then return .call fd.name []
  let f := constantMaker (out.funs.filter (isConstantMaker ·.name)).length
  modify fun st => { st with
    out := { st.out with
      funs := st.out.funs ++ [⟨f, [], writtenTy t, body, none, false⟩]
      order := if st.checking then st.out.order ++ [.func st.out.funs.length] else st.out.order } }
  return .call f []

end MojoGrimoire.Comptime
