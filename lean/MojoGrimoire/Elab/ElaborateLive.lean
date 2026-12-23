import MojoGrimoire.Elab.Elaborate

/-!
The slots that elaboration finds live before a statement or a block are
those of the liveness analysis, `liveStmt` and `liveBlock`. Elaboration
takes the slots live before an `if` from its elaborated branches, and
computes those live before a loop once, for its body and for the block
around it, so that it does not walk those blocks again to find them
(#304); these theorems say that it finds the same slots, in the same
order, as the analysis.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

mutual
/-- The slots that `elabStmtLive` finds live before a statement are those
of `liveStmt`. -/
theorem elabStmtLive_fst (ctx : Ctx) (s : Stmt) (after : List Place) :
    (elabStmtLive ctx s after).1 = liveStmt ctx.prog ctx.sl ctx.env s after := by
  match s with
  | .ifElse c a b =>
    simp only [elabStmtLive, elabIfWith, firstArm, liveStmt, apply_ite Prod.fst, elabBlockLive_fst _ a (blockEnd c _ after),
      elabBlockLive_fst _ b after, ite_self]
  | .whileLoop _ _ => simp only [elabStmtLive, elabLoopWith]
  | .ret _ | .loopExit _ | .pass | .drop _ | .dropIfPresent _ | .decl .. | .refDecl ..
  | .assign .. | .expr _ | .discard _ | .print _ => simp only [elabStmtLive]
termination_by structural s

/-- The slots that `elabBlockLive` finds live before a block are those of
`liveBlock`. -/
theorem elabBlockLive_fst (ctx : Ctx) (b : List Stmt) (after : List Place) :
    (elabBlockLive ctx b after).1 = liveBlock ctx.prog ctx.sl ctx.env b after := by
  match b with
  | [] => simp only [elabBlockLive, liveBlock]
  | s :: rest =>
    simp only [elabBlockLive, liveBlock, elabStmtLive_fst]
    rw [elabBlockLive_fst]
termination_by structural b
end

end MojoGrimoire.Elab
