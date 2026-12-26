import MojoGrimoire.Comptime.Decided
import MojoGrimoire.Comptime.HeldMembers
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Core.Pack
import MojoGrimoire.Core.TextTemplate

/-!
Where the elements of an `Iterable` end, in generic code (#1825).

With `X: Iterable`, the elements of a loop over an `xs: X` have the type
`X.IteratorType[origin_of(xs)].Element`. A claim says that they can be destroyed, but of the name of a
loop without `var`, and of a value that no variable holds, Mojo sees that only where a use of the
value itself is its last. It does not where the value ends

- on one way out of a branch or a loop, and is used on another;
- after a use by a reference to it, or by a function that takes any number of values of any
  types, such as `print`

(`tests/sweep/associated-types/README.md`, point 16). So each body of a loop is walked from its end.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The arguments among `args` that a call of `f` gives to a parameter that takes any number of
values, each of a type of its own. -/
def packedArgs (source : Program) (f : Name) (args : List Expr) : List Expr :=
  if ["String", templateCall].contains f then args else
  let pack? := source.funs.findSome? fun fd =>
    if fd.name == f then fd.params.findIdx? (packTyName? ·.ty |>.isSome) else none
  pack?.elim [] args.drop

/-- What a walk from the end knows of a value: the program, the name of the variable and of the
references to it, and whether a later statement uses the value after the loop around, at its next
round, and where an error is caught. -/
structure Uses where
  source : Program
  name : Name
  refs : List Name := []
  afterBreak : Bool := false
  afterRound : Bool := false
  afterError : Bool := false

/-- Whether the value is used from a statement on (`live`), and whether it then ends where the
claim is not seen (`lost`). -/
structure Ending where
  live : Bool
  lost : Bool := false

/-- Whether the expression `e` uses the value. -/
def Uses.inExpr (u : Uses) (e : Expr) : Bool := (u.name :: u.refs).any (Expr.names · e)

/-- Whether the value would end unseen after the expression `e`, which uses it. -/
def Uses.unseen (u : Uses) (e : Expr) : Bool :=
  u.refs.any (Expr.names · e) || Expr.someHolds (fun
    | .call f args => (packedArgs u.source f args).contains (.place (.var u.name)) ||
        f == condCall && match args with
          | [_, a, b] => Expr.names u.name a != Expr.names u.name b
          | _ => false
    | .binary .and a b | .binary .or a b => !Expr.names u.name a && Expr.names u.name b
    | .method _ "format" args => args.contains (.place (.var u.name))
    | _ => false) e

/-- What the expressions `es` do before what `after` says. -/
def Uses.before (u : Uses) (es : List Expr) (after : Ending) : Ending :=
  if !es.any u.inExpr then after else
  { live := true, lost := after.lost || !after.live && es.any u.unseen }

mutual
/-- How the value ends from the statement `s` on, when `after` says how from the one after it. -/
def Uses.stmt (u : Uses) (after : Ending) : Stmt → Ending
  | .ifElse c a b =>
    let handled := u.block after b
    if c matches .call "$try" [] then
      let tried := { u with afterError := handled.live }.block after a
      { live := tried.live || handled.live, lost := tried.lost || handled.lost }
    else
    let taken := u.block after a
    let (_, c) := numberOf c
    match c with
    | .bool true => taken
    | .bool false => handled
    | _ => u.before [c] { live := taken.live || handled.live, lost := taken.lost || handled.lost || taken.live != handled.live }
  | .whileLoop c b =>
    let (_, c) := numberOf c
    let steps := match c with
      | .call f _ => (loopBinding? f).isSome
      | _ => false
    let used := !steps && u.inExpr c || (u.block { live := false } b).live
    let round := used || after.live
    let body := { u with afterBreak := after.live, afterRound := round }.block { live := round } b
    let ending : Ending := { live := round || body.live, lost := after.lost || body.lost || used && !after.live && c != .bool true }
    if steps then u.before [c] ending else ending
  | .loopExit .breakLoop => { live := u.afterBreak }
  | .loopExit .continueLoop => { live := u.afterRound }
  | .ret e => u.before e.toList { live := false }
  | .expr (.call "$raise" es) => u.before es { live := u.afterError }
  | .print es =>
    let ending := u.before es after
    { ending with lost := ending.lost || !after.live && es.contains (.place (.var u.name)) }
  | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e => u.before [e] after
  | .assign p e => u.before [e, .place p] after
  | .pass | .decl _ _ none | .loopExit _ | .drop _ | .dropIfPresent _ => after

/-- How the value ends from the statements `ss` on, when `after` says how from the one after them. -/
def Uses.block (u : Uses) (after : Ending) : List Stmt → Ending
  | [] => after
  | .refDecl y (.place p) :: rest =>
    let u := if (u.name :: u.refs).contains (placeRoot p) then { u with refs := y :: u.refs } else u
    u.stmt (u.block after rest) (.refDecl y (.place p))
  | s :: rest => u.stmt (u.block after rest) s
end

/-- Notes the error of a value called `x` that ends where Mojo sees no claim. It comes after the
errors of types. -/
def noteLost (sc : Scope) (x : Name) : M Unit :=
  modify fun st => { st with late := st.late ++ [⟨sc.within.name, .missingExplicitDestruction x⟩] }

/-- Refuses the loop with the header `f` that gives the name `x` to each element and has the
body `body`, as written, in the scope `sc`, where an element of an `Iterable` ends unseen. -/
def refuseElement (sc : Scope) (f x : Name) (body : List Stmt) : M Unit := do
  let st ← get
  unless st.checking && f != LoopBinding.var.header do return
  unless isElementOfIterable st.out ((← typeOf sc (.place (.var x))).getD .unknown) do return
  let ending := ({ source := st.source, name := x } : Uses).block { live := false } body
  if f == LoopBinding.ref.header || ending.lost then
    noteLost sc x

/-- Refuses the value `e`, which a call gives and no variable holds, if it is an element of an `Iterable`:
one among any number of arguments, or one that a reference names. -/
def refuseMade (sc : Scope) (e : Expr) : M Unit := do
  let st ← get
  unless st.checking && (e matches .call "next" _ | .method _ "__next__" []) do return
  if isElementOfIterable st.out ((← typeOf sc e).getD .unknown) then noteLost sc "(expression temporary)"

end MojoGrimoire.Comptime
