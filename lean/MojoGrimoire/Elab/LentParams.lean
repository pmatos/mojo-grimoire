import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Turns

/-!
The parameters that a call lends its argument to, whatever the type of the argument (#1594, rule 4 of
`tests/sweep/destruction/README.md`).

A call is done with a value that passes in registers, such as an `Int`, once the value is read. But where
the type of the parameter is a type parameter of a generic function, or of the struct of a method, the function
is settled for every type at once, and takes a reference. So `h(v.n)` for `def h[S: Intable](x: S)` keeps `v`
until the call returns. `Program.copied` has these parameters, among the places that generic code never moves.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

/-- The name under which `Program.copied` has what the function `f` borrows (`withLent`). -/
def lentKey (f : Name) : Name := "(" ++ f

/-- Whether `f` is a `lentKey`. What stands under it says nothing of the variables of another function that have the same name. -/
def isLentKey (f : Name) : Bool := f.startsWith "("

/-- The program `prog`, whose `copied` has its variables once more under the `lentKey` of their function. -/
def withLent (prog : Program) : Program :=
  if prog.copied.isEmpty then prog else
  { prog with copied := prog.copied ++ (prog.copied.filter (·.2 matches .var _)).map fun (f, p) => (lentKey f, p) }

/-- The name under which `Program.copied` has what is only in the first of several functions with the name `f`. The others have a
number in their name (`overloadName`). -/
def firstKey (f : Name) : Name := f ++ "$0"

/-- The program `prog` as the function `f` sees it: its `copied` are those of `f`, and what each function borrows. -/
def seenIn (prog : Program) (f : Name) : Program :=
  { prog with copied := prog.copied.filter fun (g, _) => g == f || g == baseName f || g == firstKey f || isLentKey g }

/-- Whether a call of `f` lends its argument to the parameter `prm`, of a type that is a type parameter in the declaration,
whatever the turns of its arguments. -/
def isLent (prog : Program) (f : Name) (prm : Param) : Bool :=
  let f := calleeName f
  prm.conv == .read && prog.copied.any fun (g, p) => p == .var prm.name && (g == lentKey f || g == lentKey (baseName f))

end MojoGrimoire.Elab
