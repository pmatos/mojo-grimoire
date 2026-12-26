import MojoGrimoire.Comptime.Scope

/-!
A method of a struct with parameters that is named without a call, as in `var f = v.m`
(#2048). A struct that arguments make has only the methods that something calls, so the
name alone does not bring the method.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The program `prog`, where the rejection `r` is for a member that the struct `x` does
not have, with the methods of that name that the struct `x` was made from: what the name
means there is what it means for a struct without parameters. They have no body and no
result, and as many parameters as set them apart. -/
def withNamedMethods (st : State) (prog : Program) (r : Rejection) : Option Program := do
  let .unknownAttribute x m := r.error | none
  let (s, _) ← st.structs.lookup x
  let sd ← findStruct st.source s
  let named := sd.methods.countP (·.name == m)
  guard (named != 0)
  let methods := (List.range named).map fun i =>
    { name := m, result := .noneType, body := stubBody
      params := { conv := .read, name := "self", ty := .struct x } ::
        (List.range i).map fun j => { conv := .read, name := s!"x{j}", ty := .int } : FunDecl }
  pure { prog with structs := prog.structs.map fun d => if d.name == x then { d with methods := d.methods ++ methods } else d }

end MojoGrimoire.Comptime
