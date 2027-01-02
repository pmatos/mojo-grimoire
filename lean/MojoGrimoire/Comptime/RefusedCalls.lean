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

/-- How many functions of the program the name `e` has, when one of them has parameters in brackets, and none
when `e` is no such name. -/
def openFunctions (sc : Scope) (e : Expr) : M Nat := do
  let .place (.var x) := e | return 0
  if (sc.names.lookup (sc.real x)).isSome then return 0
  let own ← candidates (sc.real x)
  pure (if own.any fun (_, _, sig) => !sig.params.isEmpty then own.length else 0)

/-- The error of the operator `op` between `a` and `b` that no types tell: on its left stands a parameter
`*ns: X`, or the name of one function with parameters in brackets, which has no operators, or on its right stands
the name of such a function, or of several, which is a value for none of the methods of the left side. One method
says that its argument is wrong, and a literal has several, as the equality of a `String` has (#934). -/
def refusedOperator (r : Reader) (sc : Scope) (op : BinOp) (a b : Expr) : M (Option CheckError) := do
  let m := binaryMethod op
  if ← standsForValues r sc a then return some (.missingMethod (.struct "ParameterList") m)
  let truth := op == .and || op == .or
  let left ← openFunctions sc a
  if left == 1 then return some (.missingMethod (.struct "FunctionLiteral") (if truth then "__bool__" else m))
  if left != 0 || truth || (← openFunctions sc b) == 0 then return none
  let some t ← typeOf sc a | return none
  let equality := op == .eq || op == .ne
  let several : Bool ← match t with
    | .struct x => do
      let st ← get
      let sd := findStruct st.source ((st.structs.lookup x).elim x (·.1))
      -- A struct of the library, such as a tuple, has one method for its equality.
      if !(sd.elim equality fun sd => sd.methods.any (·.name == m)) then return none
      pure (sd.any (·.methods.countP (·.name == m) > 1))
    | .array .. => if equality then pure false else return some (.missingMethod t m)
    | .string => pure (equality || a matches .str _)
    | _ => pure (op == .pow || a matches .int _ | .num _ | .str _)
  pure (some (if several then .noMatchingMethod m else .typeMismatch t .unknown))

/-- The error of `brackets` after the name `g` of functions of the program, or of a value that a
function type bounds, none of which has parameters there. -/
def refusedBrackets (sc : Scope) (g : Name) (brackets : List BracketArg) : M (Option CheckError) := do
  if let some .dynamic := sc.names.lookup (sc.real g) then
    if let some t@(.struct s) ← typeOf sc (.place (.var (sc.real g))) then
      let st ← get
      let indexed := (findStruct st.out s).any (·.methods.any (·.name == "__getitem__"))
      if !indexed && !(callTypes st t).isEmpty then return some (.arityMismatch "__call__" 0 brackets.length)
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
