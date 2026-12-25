import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.Arguments

/-!
Calls that no declaration takes, whatever the types of their arguments are:
brackets after a name that has no parameters there, the values of a parameter
`*ns: X` given to what takes a list, and a function with `**k` in a constant.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `e` is a parameter `*ns: X` in brackets, which stands for values (`heldValues?`). -/
def standsForValues (r : Reader) (sc : Scope) (e : Expr) : M Bool := do
  let .place q := e | return false
  return ((← r.known sc q).bind heldValues?).isSome

/-- The error of a call of `f` that asks what the values of a parameter `*ns: X` in brackets, among
the arguments `args`, do not tell: they are no list and have only a length, a text and elements. -/
def lackedByValues (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (Option CheckError) := do
  if f == "List" then
    if let [e] := args then if ← standsForValues r sc e then return some (.noMatchingInit (.struct "List"))
  if f == inCall || f == notInCall then
    if let [_, e] := args then
      if ← standsForValues r sc e then return some (.missingMethod (.struct "ParameterList") "__contains__")
  return none

/-- The error of the operator `op` whose left side `a` is such a parameter. -/
def operatorOnValues (r : Reader) (sc : Scope) (op : BinOp) (a : Expr) : M (Option CheckError) := do
  return if ← standsForValues r sc a then some (.missingMethod (.struct "ParameterList") (binaryMethod op)) else none

/-- The error of `brackets` after the name `g` of functions of the program, none of which has
parameters there. -/
def refusedBrackets (sc : Scope) (g : Name) (brackets : List BracketArg) : M (Option CheckError) := do
  let own ← candidates (sc.real g)
  return if (sc.names.lookup (sc.real g)).isSome || own.isEmpty then none else some (noBrackets g (own.length > 1) brackets)

/-- The error of brackets after the method `m`, which only structs of the program `source` have, and
none with parameters there. -/
def refusedMethodBrackets (source : Program) (m : Name) : Option CheckError :=
  if !source.structs.any (fun sd => sd.methods.any (·.name == m)) || source.structs.any (fun sd => (sd.fields.lookup m).isSome) then none
  else some (if source.structs.any fun sd => sd.methods.countP (·.name == m) > 1 then .noMatchingMethod m else .arityMismatch m 0 1)

/-- Whether a call of `f` in the scope `sc` gives a constant and `f` has a `**k`: a constant has no
dictionary, though a function that it calls may make one. -/
def needsDictionary (sc : Scope) (f : Name) : M Bool := do
  if !sc.static then return false
  return (← candidates (sc.real f)).any fun (_, fd, _) => fd.params.any fun p => (keywordsOf? p.name).isSome

end MojoGrimoire.Comptime
