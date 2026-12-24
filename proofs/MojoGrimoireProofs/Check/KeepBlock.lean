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

mutual
/-- The statements whose operands are plain: an expression statement, a
`print`, a `return`, a declaration with a plain initializer or a literal
of plain elements, an assignment of a variable, and a conditional and a
loop of plain statements. -/
def plainStmt : Stmt → Bool
  | .pass => true
  | .expr e => plainExpr e
  | .print args => plainArgs args
  | .ret none => true
  | .ret (some e) => plainExpr e
  | .decl _ _ init => plainInit init
  | .assign (.var _) e => plainExpr e
  | .ifElse c yes no => plainExpr c && plainBlock yes && plainBlock no
  | .whileLoop c body => plainExpr c && plainBlock body
  | _ => false

/-- A block of plain statements. -/
def plainBlock : List Stmt → Bool
  | [] => true
  | s :: rest => plainStmt s && plainBlock rest
end

mutual
/-- A plain statement holds no `break` or `continue`. -/
theorem plainStmt_ownExits : (s : Stmt) → plainStmt s = true → Stmt.ownExits s = false
  | .ifElse _ yes no, h => by
    simp only [plainStmt, Bool.and_eq_true] at h
    simp [Stmt.ownExits, plainBlock_ownExits yes h.1.2, plainBlock_ownExits no h.2]
  | .loopExit _, h => by simp [plainStmt] at h
  | .pass, _ | .expr _, _ | .ret _, _ | .decl .., _ | .assign .., _ | .print _, _
  | .whileLoop .., _ | .refDecl .., _ | .discard _, _ | .drop _, _ | .dropIfPresent _, _ => rfl

/-- A plain block holds no `break` or `continue`. -/
theorem plainBlock_ownExits : (b : List Stmt) → plainBlock b = true → blockOwnExits b = false
  | [], _ => rfl
  | s :: rest, h => by
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [blockOwnExits, plainStmt_ownExits s hs, plainBlock_ownExits rest hr]
end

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
