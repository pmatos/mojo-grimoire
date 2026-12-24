import MojoGrimoire.Parse.Iterators
import MojoGrimoire.Parse.String

/-!
What the functions of the prelude take from an iterator over a text (#1820):
its length, its next part, and the list of its parts, which stands for the
iterator where one is walked.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The list of the parts that the inferred iterator `r` over a text still
gives, or `r` itself when it is none. A list of values is one of its own when
it is `kept`, and otherwise one that refers to the text. -/
def iterPieces (kept : Bool) (r : Expr × Option Ty) : Expr × Option Ty :=
  match r.2.bind textIter?, r.1 with
  | none, _ => r
  | some op, .call f [text] =>
    if (stringOp f).any fun g => (g matches .iter ⟨.make, _, _⟩) then
      let (g, views) := viewedArgs f
      let pieces := name op
      let callee := if stringLiteralCall g then stringLiteralCallee pieces else stringCallee pieces
      (.call (viewedCallee callee views) [text], some (.list (op.pieces.part op.lasting)))
    else rest op r.1
  | some op, e => rest op e
where
  /-- The name of the operation that gives the parts of a text in a list. -/
  name (op : IterOp) : Name :=
    let own := op.lasting || kept && (op.pieces matches .values _)
    "$" ++ op.piece ++ (if own then lastingMark else "")
  /-- The parts of the text that the iterator `e` still shows. -/
  rest (op : IterOp) (e : Expr) : Expr × Option Ty :=
    let shown := Expr.call (stringCallee { op with step := .rest }.method) [borrowedTransfer e]
    (.call (viewedCallee (stringCallee (name op)) [0]) [shown], some (.list (op.pieces.part op.lasting)))

/-- The call of the prelude's function `f` with the inferred arguments `args`,
the only one an iterator over a text. `List` gives the list of its parts,
which is one already when the parts are views (`walkedArgs`), and `List[T]`
does where they are of the type `T`. -/
def iterFunction (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (f == "List" || f.startsWith "List[" || ["len", "next", "iter", "Bool"].contains f && builtinName prog f)
  let [(e, t)] := args.get | none
  if f.startsWith "List[" then
    let op ← t.bind textIter?
    guard (appliedName "List" [Print.tyText op.part] == f)
    return iterPieces true (e, t)
  if f == "List" then
    let .call g _ := e | none
    let some (.pieces op false) := stringOp g | none
    guard (t == some (.list textSpan) && loopedPieces.any (·.2 == op))
    return (e, t)
  if f == "iter" && (textTy t || viewsText t) then return (.call (noMatchName f) [e], none)
  guard (t.any isTextIter)
  if f == "iter" then return (e, t)
  if f == "Bool" then return (.call (noMatchName "Bool") [e], none)
  return receiverCall t (if f == "len" then "__len__" else "__next__") (borrowedTransfer e) []

/-- The inferred arguments `args` of the prelude's `f`, each iterator over a
text as the list of its parts when `f` walks it. -/
def walkedArgs (prog : Program) (f : Name) (args : List (Expr × Option Ty)) : List (Expr × Option Ty) :=
  if f == "List" && (findStruct prog f).isNone || iteratorFunctions.contains f && builtinName prog f then
    args.map (iterPieces (f == "List"))
  else args

end MojoGrimoire.Parse
