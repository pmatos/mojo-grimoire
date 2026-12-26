import MojoGrimoire.Check.Binding

/-!
The names of the parameters of a pointer's methods (#1822), by which a call may
give them an argument (#1740).

`p.unsafe_offset(1)`, `p.unsafe_write(x)` and the comparisons take their argument
by its place alone, so that a name fits none of their forms. `p.unsafe_load(offset=1)`
and `p.unsafe_store(offset=1, val=x)` have names.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The overloads of the method `m` of a pointer, each by its parameters; none when the
model does not name them. Methods that have forms of their own for a name, such as
`unsafe_write(copy=x)`, are not among them (`pointerKeywords?`). -/
def pointerParameters (m : Name) : List (List Formal) :=
  let named (kind : ParamKind) (xs : List Name) : List Formal := xs.map fun x => ⟨x, kind, none⟩
  match (m.takeWhile (· != '[')).toString with
  | "unsafe_offset" => [named .positional ["offset"], named .positional ["offset"]]
  | "unsafe_write" => [named .positional ["value"], named .keyword ["copy"], named .keyword ["init_with"]]
  | "__eq__" | "__ne__" | "__lt__" | "__le__" | "__gt__" | "__ge__" =>
    [named .positional ["rhs"], named .positional ["rhs"]]
  | "unsafe_load" => [[], named .regular ["offset"]]
  | "unsafe_store" => [named .regular ["offset", "val"], named .regular ["val"]]
  | "__add__" => [named .regular ["offset"]]
  | "__sub__" => [named .regular ["rhs"]]
  | "unsafe_take_pointee" | "unsafe_deinit_pointee" => [[]]
  | "unsafe_deinit_pointee_with" => [named .positional ["deinit_func"]]
  | _ => []

end MojoGrimoire.Check
