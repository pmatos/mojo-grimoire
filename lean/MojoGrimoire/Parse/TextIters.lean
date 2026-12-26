import MojoGrimoire.Parse.Iterators
import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.String

/-!
The iterators over a text (#1820): what makes one, and the list of its parts,
which stands for the iterator where a loop walks one that no variable holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The iterator that the method `m` makes of the text `p` of the type `t`
(`textIterKinds`). It holds a view of the text, or a `StaticString`. -/
def TyEnv.textIterator? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let g ← textIterKinds.lookup m
  guard ((textTy t || viewsText t) && args.get.isEmpty)
  guard !(["bytes", "grapheme_indices"].contains m && t matches some (.str _))
  let e := match p with | .deref _ e => e | p => .place p
  let (e, u) := if t == some staticText then (e, t) else if t matches some (.str _) then staticOf e
    else if t == some .string then env.heldElement prog (wholeTextOf e) else env.heldElement prog (e, t)
  let t := iteratorOf g [← u]
  pure (construction t [borrowedTransfer e], some t)

/-- The text that the iterator `e` of the type `t` walks and the method that made it,
when `e` makes one (`TyEnv.textIterator?`). -/
def textWalked? (e : Expr) (t : Ty) : Option ((Expr × Option Ty) × Name) := do
  let (m, g) ← textIterKinds.find? fun (_, g) => genericOf? (typeName t) == some g
  let .list _ [.call _ [held]] := e | none
  let text := match held with
    | .method (.deref _ (.call f [e])) "$hold" _ =>
      if f == stringCallee wholeText then (e, some .string) else (.call f [e], some textSpan)
    | .method (.deref _ e) "$hold" _ => (e, some textSpan)
    | .method p "$hold" _ => (.place p, some textSpan)
    | e =>
      if t == iteratorOf g [staticText] then textOf (e, some staticText)
      else (.method (match e with | .place p => p | e => .deref "$refHeld" e) heldShown [], some textSpan)
  pure (text, m)

/-- The list of the parts that the iterator `r` gives, when `r` makes one over a
text, or `r` itself. A list of values is one of its own when it is `kept`,
and otherwise one that refers to the text. -/
def iterPieces (kept : Bool) (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.2.bind (textWalked? r.1) with
  | none => r
  | some ((e, t), m) =>
    match loopedPieces.lookup m with
    | none => r
    | some op =>
      let own := kept && op matches .values _
      receiverCall t ("$" ++ m ++ (if own && t == some .string then lastingMark else "")) (borrowedTransfer e) []

/-- The call of the prelude's function `f` with the inferred arguments `args`,
the only one an iterator over a text. `List` gives the list of its parts,
which is one already when the parts are views (`walkedArgs`), and `List[T]`
does where they are of the type `T`. A text itself has no iterator. -/
def iterFunction (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "List" || f.startsWith "List[" || f == "iter" && builtinName prog f)
  let [(e, t)] := args.get | none
  if f.startsWith "List[" then
    let r@(_, some (.list u)) := iterPieces true (e, t) | none
    guard ((t.bind (textWalked? e)).isSome && appliedName "List" [Print.tyText u] == f)
    return r
  if f == "List" then
    let .call g _ := e | none
    let some (.pieces op false) := stringOp g | none
    guard (t == some (.list textSpan) && loopedPieces.any (·.2 == op))
    return (e, t)
  guard (textTy t || viewsText t)
  return (.call (noMatchName f) [e], none)

/-- The inferred arguments `args` of the prelude's `f`, each iterator over a
text as the list of its parts when `f` walks it, as `List` does and as an
iterator function in the head of a loop. -/
def walkedArgs (prog : Program) (f : Name) (args : List (Expr × Option Ty)) (loop := false) : List (Expr × Option Ty) :=
  if f == "List" && (findStruct prog f).isNone || loop && iteratorFunctions.contains f && builtinName prog f then
    args.map (iterPieces (f == "List"))
  else args

end MojoGrimoire.Parse
