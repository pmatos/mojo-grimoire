import MojoGrimoire.Comptime.HeldMembers
import MojoGrimoire.Comptime.Grant

/-!
Variables whose type a claim gives an end too late (#1945).

A claim that a `comptime if` or a `comptime assert` makes, such as
`conforms_to(T, Deinitable)`, says nothing of a variable that is there already: Mojo
does not destroy that one, though it destroys one that the branch declares. So each way
through the body must give it away. A `where` clause holds from the start
(`tests/sweep/conditional-conformance/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What the ways through statements do with a variable: whether one of them leaves the
function and keeps it (`left`), and what those that go on do, if any does: `some true` if
one of them keeps it. -/
structure Ways where
  left : Bool := false
  goesOn : Option Bool := some true

mutual
/-- What the ways through the statement `s` do with the variable `x`. A loop, and code
whose errors are caught, count as giving it away if a part of them does. Nothing goes on after
`comptime assert False`. -/
def waysThrough (x : Name) : Stmt → Ways
  | .ifElse c a b =>
    if moves x (.discard c) then { goesOn := some false } else
    if c matches .call "$try" _ | .call "$finally" _ then { goesOn := some !(anyGivesAway x a || anyGivesAway x b) } else
    let (p, q) := (waysOf x a, waysOf x b)
    { left := p.left || q.left
      goesOn := match p.goesOn, q.goesOn with
        | some u, some v => some (u || v)
        | u, v => u <|> v }
  | .whileLoop c b => { goesOn := some !(moves x (.discard c) || anyGivesAway x b) }
  | .ret e => { left := !givesAway x (.ret e), goesOn := none }
  | .expr (.call "$ctassert" (.bool false :: _)) => { goesOn := none }
  | .expr (.call "$raise" es) => { left := !givesAway x (.expr (.call "$raise" es)), goesOn := none }
  | s => { goesOn := some !givesAway x s }

/-- What the ways through the statements `ss` do with the variable `x`. -/
def waysOf (x : Name) : List Stmt → Ways
  | [] => {}
  | s :: ss =>
    let w := waysThrough x s
    if w.goesOn != some true then w else
    let w' := waysOf x ss
    { w' with left := w.left || w'.left }
end

/-- Whether some way through the statements `ss` keeps the variable `x`. -/
def keptThrough (x : Name) (ss : List Stmt) : Bool :=
  let w := waysOf x ss
  w.left || w.goesOn == some true

/-- Whether a claim that is not among `facts` gives a value of the type `t` its end. -/
def endClaimed (st : State) (facts : List Claim) (t : Ty) : Bool :=
  match t with
  | .struct a => st.widened.contains (a, "Deinitable") && st.conforms.any fun (b, k, claim, _) =>
    b == a && k == "Deinitable" &&
      !(if isArchetype st.out a then facts.contains claim else proved? facts claim == some true)
  | _ => false

/-- The variables that the statements declare with a type before a `comptime assert`, each
with that and the statements after it. -/
def typedBefore : List Stmt → List (Name × Ty × List Stmt)
  | .expr (.call "$ctassert" _) :: _ | [] => []
  | .decl x t _ :: rest =>
    (if t == .unknown || (constName? x).isSome then [] else [(x, t, rest)]) ++ typedBefore rest
  | _ :: rest => typedBefore rest

/-- Notes the error of the first variable of the function `fd` at the place `slot` that a
way through the body keeps though only a claim made after its declaration gives it an end: a
parameter that owns its value, or a variable of the body whose declaration has a type. `names` are the names
in scope, and `facts` the claims that hold in the whole body. -/
def refuseClaimed (r : Reader) (slot : Slot) (names : List (Name × Meaning)) (facts : List Claim) (fd : FunDecl) : M Unit := do
  unless (← get).checking && (← get).widened.any (·.2 == "Deinitable") do return
  let owned := (fd.params.filter (·.conv == .owned)).map fun p => (p.name, p.ty, fd.body)
  let sc : Scope := { names, within := { fd with body := [] } }
  for (x, t, rest) in owned ++ typedBefore fd.body do
    if !keptThrough x rest then continue
    if endClaimed (← get) facts (← r.ty { sc with static := true } t) then
      return ← modify fun st => { st with late := st.late ++ [⟨slot.place st.out, .missingExplicitDestruction x⟩] }

end MojoGrimoire.Comptime
