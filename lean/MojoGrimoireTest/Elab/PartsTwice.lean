import MojoGrimoire.Elab.Parts

/-!
The scan of assigned parts as #723 first wrote it, which scans a loop's
body twice, and the theorem that the scan of `MojoGrimoire.Elab.Parts`,
which follows a first iteration's paths without scanning it, finds the
same parts (#834). The doubled scan used only the paths that the first
scan left, not its parts, and took time exponential in the depth of nested
loops. Only its loop arm is the reference: a later change to another arm
of `scanStmt` makes the same change to the same arm here.
-/

namespace MojoGrimoireTest.Elab.PartsTwice

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

mutual
/-- `scanStmt` with the body of a loop scanned twice. -/
def scanStmtTwice (prog : Program) (env : TyEnv) (refs : List Name)
    (held empty : List (Name × Path)) (s : Stmt) : Scan :=
  match s with
  | .decl x _t init =>
    ⟨[], if init.isSome then markHeld held x [] else held,
      match init with | some e => fillEmpty (emptyExpr empty e) x [] | none => empty, false⟩
  | .refDecl _ e => ⟨[], held, emptyExpr empty e, false⟩
  | .assign p e =>
    let (x, path) := splitPlace p
    let empty := emptyExpr empty e
    let here := if path.isEmpty then [] else
      match placeTyOf prog env p, placeTyOf prog env (.var x) with
      | some t, some rt =>
        if splitPlace.indexed p || throughTransfer p || refs.contains x then []
        else if holdsAbove held empty x path && needsDrop t then [(x, rt, path)] else []
      | _, _ => []
    ⟨here, markHeld held x path, fillEmpty empty x path, false⟩
  | .expr (.place p) | .expr (.transfer p) => ⟨[], held, emptyPlace empty p, false⟩
  | .expr e | .discard e => ⟨[], held, emptyExpr empty e, false⟩
  | .print es => ⟨[], held, emptyExprs empty es, false⟩
  | .ret _ => ⟨[], [], [], true⟩
  | .ifElse c a b =>
    let yes := scanBlockTwice prog env refs held (emptyExpr empty c) a
    let no := scanBlockTwice prog env refs held (emptyExpr empty c) b
    ⟨yes.parts ++ no.parts, union yes.held no.held,
      emptyAfterIf yes.held yes.empty no.held no.empty, yes.returns && no.returns⟩
  | .whileLoop c body =>
    let first := scanBlockTwice prog env refs held (emptyExpr empty c) body
    ⟨(scanBlockTwice prog env refs first.held (emptyExpr first.empty c) body).parts, held, empty, false⟩
  | _ => ⟨[], held, empty, false⟩

/-- `scanBlock` with the body of each loop scanned twice. -/
def scanBlockTwice (prog : Program) (env : TyEnv) (refs : List Name)
    (held empty : List (Name × Path)) : List Stmt → Scan
  | [] => ⟨[], held, empty, false⟩
  | s :: rest =>
    let here := scanStmtTwice prog env refs held empty s
    if here.returns then here else
    let env := match s with
      | .decl x t _ => (x, t) :: env
      | _ => env
    let refs := match s with
      | .refDecl x _ => x :: refs
      | _ => refs
    let tail := scanBlockTwice prog env refs here.held here.empty rest
    ⟨here.parts ++ tail.parts, tail.held, tail.empty, tail.returns⟩
end

mutual
/-- The scan of a statement finds what the doubled scan finds. -/
theorem scanStmt_twice (prog : Program) (s : Stmt) :
    ∀ (env : TyEnv) (refs : List Name) (held empty : List (Name × Path)),
      scanStmtTwice prog env refs held empty s = scanStmt prog env refs held empty s := by
  intro env refs held empty
  match s with
  | .ifElse c a b =>
    simp only [scanStmtTwice, scanStmt, scanBlock_twice prog a, scanBlock_twice prog b]
  | .whileLoop c body =>
    simp only [scanStmtTwice, scanStmt, scanBlock_twice prog body,
      ← scanBlock_state prog env refs held (emptyExpr empty c) body]
  | .expr e => cases e <;> rfl
  | .pass | .decl .. | .refDecl .. | .assign .. | .discard _ | .print _ | .ret _ | .loopExit _
  | .drop _ | .dropIfPresent _ => rfl

/-- The scan of a block finds what the doubled scan finds. -/
theorem scanBlock_twice (prog : Program) (b : List Stmt) :
    ∀ (env : TyEnv) (refs : List Name) (held empty : List (Name × Path)),
      scanBlockTwice prog env refs held empty b = scanBlock prog env refs held empty b := by
  intro env refs held empty
  match b with
  | [] => rfl
  | s :: rest =>
    simp only [scanBlockTwice, scanBlock, scanStmt_twice prog s, scanBlock_twice prog rest]
    rfl
end

/-- The assigned parts of a body are those that the doubled scan finds. -/
theorem assignedParts_twice (prog : Program) (env : TyEnv) (params : List Param)
    (body : List Stmt) :
    assignedParts prog env params body =
      orderedParts prog (scanBlockTwice prog env [] (startHeld params) [] body).parts := by
  rw [assignedParts, scanBlock_twice]

end MojoGrimoireTest.Elab.PartsTwice
