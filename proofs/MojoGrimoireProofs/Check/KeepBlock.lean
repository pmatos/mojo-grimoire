import MojoGrimoireProofs.Check.KeepNames

/-!
In a function with no origin, checking a statement of plain operands
keeps the record of every variable it does not write: it may add
variables before the others, but none of that name, and it keeps the
names of the others. A scope keeps the record and the names of all the
variables, since it removes the variables it adds. The drops proof of
#34 step 5 (`34-5d-drops`) and #35 step 3 use `checkScope_keeps` and
`settles_cons` as they are. They are to extend `plainStmt` and
`checkStmt_settles` to the statements they admit that are not plain yet,
such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- Whether a `return` of the function `sig` assigns its value to `self`. -/
def returnsSelf (sig : FunDecl) : Bool :=
  sig.result == .noneType && sig.params.head?.any (·.conv == .out)

mutual
/-- The variables whose record checking the plain statement `s` of the
function `sig` may change: the one it declares or assigns, the one a
`return` moves out, `self` when a `return` assigns it, and those of its
blocks. A plain call may still write, as it runs, a variable passed to a
`mut` parameter. -/
def stmtWrites (sig : FunDecl) : Stmt → List Name
  | .decl y .. => [y]
  | .assign p _ => [(splitPlace p).1]
  | .ret (some e) => (if returnsSelf sig then ["self"] else []) ++
      match e with
      | .place (.var y) => [y]
      | _ => []
  | .ifElse _ yes no => blockWrites sig yes ++ blockWrites sig no
  | .whileLoop _ body => blockWrites sig body
  | _ => []

/-- The variables whose record checking a plain block may change. -/
def blockWrites (sig : FunDecl) : List Stmt → List Name
  | [] => []
  | s :: rest => stmtWrites sig s ++ blockWrites sig rest
end

end MojoGrimoire.Check.Untouched
