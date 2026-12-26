import MojoGrimoire.Check.Generics

/-!
The types whose values can be tested for truth, as `any`, `all` and `assert_true`
ask it of what they are given (#1824).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of the type `t` can be tested for truth. -/
def isBoolable (prog : Program) : Ty → Bool
  | .num _ | .bool | .string | .list _ => true
  | t => conformsTo prog t "Boolable"

end MojoGrimoire.Parse
