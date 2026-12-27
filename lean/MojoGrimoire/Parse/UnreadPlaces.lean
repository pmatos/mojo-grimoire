import MojoGrimoire.Core.Moves
import MojoGrimoire.Parse.DictValues
import MojoGrimoire.Parse.InferStmt

/-!
A statement that only names a place (#1582).

`s[i]` on a line of its own names a place and does not read it. Where the
struct of `s` has a setter beside its getter, the place could as well be
written, so the getter would only run for a read, and it does not run at all.
Only the operations inside the indices do. A struct with a getter alone, a
list, an array and a pointer have no such place: the getter gives a value or a
reference, and is called.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The index parameters of the getter of a value of the type `t` that has a
setter beside it, and whether the getter takes each index as a reference, as a
dictionary takes its key. -/
def settableIndices? (prog : Program) (t : Option Ty) : Option (List (Param × Bool)) :=
  match declaredMethod prog t "__getitem__", declaredMethod prog t "__setitem__" with
  | some (_, ⟨_, _ :: ps, _, _, _, _⟩), some _ => some (ps.map fun prm => (prm, prm.conv matches .ref || t.any isDictTy))
  | _, _ => none

/-- Whether the value `i` fits the index parameter `prm` of a getter, so that
the subscript has no error of its own to report. -/
def fitsIndex (prog : Program) (env : TyEnv) (prm : Param) (i : Expr) : Bool :=
  (argumentFor prog env prm.ty (inferExpr prog env prm.ty i)).isSome

/-- The variable that takes an index that nothing reads: it dies at once, as any
variable that is never read. -/
def unreadName : Name := "unread$"

mutual
/-- What runs of the place `p`, a target that nothing reads: the statements
that evaluate the operations in its indices, from the inside out. It is none
when a getter must run to find `p`, or `p` has an error to report. -/
def unreadPlace? (prog : Program) (env : TyEnv) : Place → Option (List Stmt)
  | .var x => if (env.lookup x).isSome then some [] else none
  | .field p f => do
    let ss ← unreadPlace? prog env p
    guard (env.placeTy prog (.field p f)).isSome
    pure ss
  | .index p i => do
    let ps ← settableIndices? prog (env.placeTy prog p)
    let inner := match p with
      | .deref _ e => [.discard e]
      | p => (unreadPlace? prog env p).getD [.expr (.place p)]
    match i with
    | .call f es =>
      if f == indicesCall || isBoundIndices f then do pure (inner ++ (← unreadIndices? prog env ps es)) else
      let [(prm, reads)] := ps | none
      guard (fitsIndex prog env prm (.call f es))
      pure (inner ++ unreadIndex prog env prm reads (.call f es))
    | i =>
      let [(prm, reads)] := ps | none
      guard (fitsIndex prog env prm i)
      pure (inner ++ unreadIndex prog env prm reads i)
  | .deref .. | .transferred _ => none

/-- What runs of the index `i`, given to the parameter `prm` of a getter that is
not called: nothing for a variable, a constant or a transfer, only the
operations in it for a place that nothing reads either, unless the getter takes
a reference to it (`reads`), and else all of it. -/
def unreadIndex (prog : Program) (env : TyEnv) (prm : Param) (reads : Bool) : Expr → List Stmt
  | .int _ | .num _ | .bool _ | .str _ | .transfer _ => []
  | .place p =>
    match unreadPlace? prog env p with
    | some ss => if reads && !p.isPath then [.decl unreadName prm.ty (some (.place p))] else ss
    | none => [.expr (.place p)]
  | i => [.decl unreadName prm.ty (some i)]

/-- What runs of the indices `is` of one subscript, given to the parameters `ps`
of a getter that is not called, in their order. -/
def unreadIndices? (prog : Program) (env : TyEnv) : List (Param × Bool) → List Expr → Option (List Stmt)
  | [], [] => some []
  | (prm, reads) :: ps, i :: is => do
    guard (fitsIndex prog env prm i)
    pure (unreadIndex prog env prm reads i ++ (← unreadIndices? prog env ps is))
  | _, _ => none
end

/-- What the statement `p`, a place alone, runs when no getter gives it
(`unreadPlace?`): none for a place without a subscript, which the checks see
as it is. Each index has a variable of its own. -/
def namedPlace? (prog : Program) (env : TyEnv) (p : Place) : Option (List Stmt) :=
  if p.isPath then none else (unreadPlace? prog env p).map fun ss => ss.zipIdx.map fun
    | (.decl x t e, n) => .decl (x ++ toString (env.vars.length + n)) t e
    | (s, _) => s

end MojoGrimoire.Parse
