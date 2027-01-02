import MojoGrimoire.Check.Generics
import MojoGrimoire.Core.Closure

/-!
What the library's functions ask of the types they are given: whether a value can be
tested for truth, as `any`, `all` and `assert_true` ask it (#1824), and how a function
takes the element that `map` gives it (#2504).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of the type `t` can be tested for truth. -/
def isBoolable (prog : Program) : Ty → Bool
  | .num _ | .bool | .string | .list _ => true
  | t => conformsTo prog t "Boolable"

/-- How a function of one argument with the type `t` takes it, the type of that, and its result: one of a function
type, or a closure that refers to no variable, since a loop gives it only the element (#2504). -/
def mapperOf? (prog : Program) (t : Ty) : Option (Conv × Ty × Ty) := do
  match t with
  | .fn (.cons _ c u .nil) v false => some (c, u, v)
  | .struct s =>
    guard (isClosureName s)
    let fd ← (← findStruct prog s).methods.find? (·.name == "__call__")
    let [_, p] := fd.params | none
    guard (fd.raises == .none && fd.origin.isNone)
    some (p.conv, p.ty, fd.result)
  | _ => none

end MojoGrimoire.Parse
