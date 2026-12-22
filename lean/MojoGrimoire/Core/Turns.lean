import MojoGrimoire.Core.Types

/-!
The order of a call's arguments when it is not that of the parameters
(#1740).

`f(b=e1, a=e2)` runs `e1` before `e2`, as they are written, and takes every
later step of the call, such as a conversion, a copy, a late getter or a
read, in the order of the parameters: that of `a`, then that of `b`. So the
name of the callee gives the *turns* of such a call: for each argument, as
the text gives them, the index of its parameter. Every rule for a call then
sees the arguments and the parameters in the order of the text, and takes a
later step in the order of the turns.
-/

namespace MojoGrimoire.Core

/-- The callee `f` of a call whose arguments have the `turns`, the index of
the parameter of each. -/
def turnedCallee (turns : List Nat) (f : Name) : Name :=
  if turns.isEmpty then f else "#" ++ ",".intercalate (turns.map toString) ++ "#" ++ f

/-- The turns of the arguments of a call of `f`, none when each stands in
its parameter's place, and the callee without them (`turnedCallee`). -/
def calleeTurns (f : Name) : List Nat × Name :=
  if !f.startsWith "#" then ([], f) else match (f.drop 1).toString.splitOn "#" with
    | ts :: rest => ((ts.splitOn ",").filterMap (·.toNat?), "#".intercalate rest)
    | [] => ([], f)

/-- The callee `f` without the turns of its arguments. -/
def calleeName (f : Name) : Name := (calleeTurns f).2

/-- What belongs to each parameter, `xs`, in the order of the arguments,
whose turns are `turns`. The parameters past those that the turns give keep
their place. -/
def inText {α : Type} (turns : List Nat) (xs : List α) : List α :=
  if turns.isEmpty then xs else turns.filterMap (xs[·]?) ++ xs.drop turns.length

/-- What belongs to each argument, `xs`, in the order of the parameters,
where `turns` gives the arguments' turns. -/
def inTurn {α : Type} (turns : List Nat) (xs : List α) : List α :=
  if turns.isEmpty then xs else
    (List.range turns.length).filterMap (fun j => (turns.idxOf? j).bind (xs[·]?)) ++
      xs.drop turns.length

/-- The turns of the arguments that `n` others precede. -/
def turnsAfter (n : Nat) (turns : List Nat) : List Nat :=
  if turns.isEmpty then [] else List.range n ++ turns.map (· + n)

end MojoGrimoire.Core
