import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Parse.MethodValues

/-!
A method of a struct as a value of compile time: `comptime h = S.me`, or `S.me` as an argument in
brackets (#934).

At run time the name `S.me` is the function that calls the method with its arguments, the first the
receiver (`MojoGrimoire.Parse.methodValue`). A constant is that function too, declared as any other
function of the program, so a call of the constant and a bound such as `F: def(mut s: S) -> Int`
treat it as they treat a function.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check

/-- The function that the name `m` after the type `t` is, when it is a method: the only one of its
name, with no parameters in brackets nor a computed `abi(…)`, and none of an `enum`. The program then has the function (`methodValue`). -/
def methodConstant? (r : Reader) (t : Meaning) (m : Name) : M (Option Meaning) := do
  let .type (.struct x) := t | return none
  -- A case of an `enum` is a value (#1810).
  if (casesOf? (← get).out (.struct x)).isSome then return none
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← instanceDecl? x s | return none
  let [(_, k)] := sd.methods.zipIdx.filter (·.1.name == m) | return none
  if (signature? (← get).source (signatureKey (some s) m 0)).isSome then return none
  -- What a computed `abi(…)` names is known once the whole program is there (`withConventions`).
  if ((← get).source.decorators.lookup s!"{s}.{m}").any (·.any (·.name == abiDecorator)) then return none
  -- A check of the declarations has every method already.
  let own ← if (← get).checking then pure m else do
    -- The same method as that of a call by its name.
    callMethod r (some x) m
    pure (((← get).keptMethods.lookup (x, k)).getD m)
  let out := (← get).out
  -- The struct's own declaration calls its type `Self`.
  let whole := { out with structs := out.structs.map fun sd => if sd.name != x then sd else
    { sd with methods := sd.methods.map (FunDecl.mapIn (Ty.substStructs [("Self", .struct x)]) id) } }
  let some fd := methodValue whole x own | return none
  let f := s!"{x}__{own}__method"
  unless (← get).out.funs.any (·.name == f) do
    modify fun st => { st with
      out := { st.out with
        funs := st.out.funs ++ [{ fd with name := f }]
        order := if st.checking then st.out.order ++ [.func st.out.funs.length] else st.out.order } }
  return some (.value (.place (.var f)) .unknown)

end MojoGrimoire.Comptime
