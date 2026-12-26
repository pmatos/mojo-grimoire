import MojoGrimoire.Comptime.KnownMembers
import MojoGrimoire.Parse.GenericCopies
import MojoGrimoire.Parse.ShownBytes

/-!
A list or an `Optional` of a member that a trait fixes, in generic code (#2057).

With `comptime E = Int` in a trait, `List[T.E]` is a list of a type of which
nothing is known, not even how its values end. So a variable of that type must be
given away, no operator compares it, and a `List[Int]` is not one
(`tests/sweep/associated-types/README.md`, point 9).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether an expression of the statement `s` itself moves the variable `x`. -/
def moves (x : Name) (s : Stmt) : Bool :=
  Stmt.someHolds (fun e => (transfersIn e).contains (.var x)) s

/-- The empty values that the block `ss` makes of a written type, `var a = List[T]()`, each
with the name of the variable and its type, where the declaration has none. -/
def madeEmpty (ss : List Stmt) : List (Name × Ty) := ss.filterMap fun
  | .decl x .unknown (some (.list u [])) => some (x, u)
  | _ => none

mutual
/-- Whether the statement may give the variable `x` away: it moves it or returns it. -/
def givesAway (x : Name) : Stmt → Bool
  | .ifElse c a b => moves x (.discard c) || anyGivesAway x a || anyGivesAway x b
  | .whileLoop c b => moves x (.discard c) || anyGivesAway x b
  | .ret (some (.place (.var y))) => x == y
  | s => moves x s

/-- Whether one of the statements may give the variable `x` away (`givesAway`). -/
def anyGivesAway (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => givesAway x s || anyGivesAway x rest
end

/-- Whether `t` is the type of the elements of a type parameter bounded by `Iterable`. -/
def isElementOfIterable (p : Program) (t : Ty) : Bool :=
  match t with
  | .struct a => p.structs.any fun b => b.archetype &&
      a == archetypeName (archetypeName b.name "IteratorType") "Element" && conformsTo p (.struct b.name) "Iterable"
  | _ => false

/-- Whether the type `t`, as written, is a list of such elements. No claim about them gives the list
an end (#1825). -/
def listsElements (r : Reader) (sc : Scope) (t : Ty) : M Bool := do
  let .list u := t | return false
  if (Ty.structNames u).all fun s => !(s.splitOn ".").contains "IteratorType" then return false
  let u ← r.ty { sc with static := true } u
  return isElementOfIterable (← get).out u

/-- Notes the error of the first variable of the function `fd` at the place `slot`, a
parameter that owns its value among them, that holds values of a member that a trait
fixes, or elements of an `Iterable`, and is never given away. It comes where each path of the body is followed. `names` are the
names in scope. -/
def refuseKept (r : Reader) (slot : Slot) (names : List (Name × Meaning)) (fd : FunDecl) : M Unit := do
  unless (← get).checking do return
  let owned := (fd.params.filter (·.conv == .owned)).map fun p => (p.name, p.ty)
  let sc : Scope := { names, within := { fd with body := [] } }
  for (x, t) in owned ++ Parse.Stmt.blockDeclared fd.body ++ madeEmpty fd.body do
    if anyGivesAway x fd.body then continue
    if (← holdsFixed r sc t) || (← listsElements r sc t) then
      return ← modify fun st => { st with late := st.late ++ [⟨slot.place st.out, .missingExplicitDestruction x⟩] }

/-- The variable that the value `e` is, or is a copy of. -/
def sourceOf : Expr → Option Name
  | .place (.var x) | .transfer (.var x) | .copy (.var x) | .method (.var x) "copy" [] => some x
  | _ => none

/-- Rejects the variable that `e` is where the type `t`, as written, holds values
of a member that a trait fixes and that of the variable does not. -/
def refuseOther (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Unit := do
  unless (← get).checking do return
  let some x := sourceOf e | return
  let u := (seenAs sc x).1
  unless u matches .list _ | .fn .. do return
  if (← holdsFixed r sc t) && !(← holdsFixed r sc u) then reject sc (.typeMismatch t u)

/-- Rejects an operator that compares such a list, or looks for a value in it. -/
def refuseOperands (r : Reader) (sc : Scope) (e : Expr) : M Unit := do
  unless (← get).checking do return
  let (m, es) ← match e with
    | .binary .eq a b => pure ("__eq__", [a, b])
    | .binary .ne a b => pure ("__ne__", [a, b])
    | .call f [_, b] => if f == inCall then pure ("__contains__", [b]) else return
    | _ => return
  for e in es do
    if let .place (.var x) := e then
      if ← holdsFixed r sc (seenAs sc x).1 then reject sc (.unprovenConstraint m)

end MojoGrimoire.Comptime
