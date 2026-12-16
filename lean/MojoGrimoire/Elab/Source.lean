import MojoGrimoire.Core.Source
import MojoGrimoire.Elab.StripRead

/-!
One elaboration maps source syntax to explicitly owned core syntax.
Erasing its ownership operations recovers the exact input source.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

/-- Elaborates a source program once. Its explicit ownership operations are
available to subsequent checks and to evaluation. -/
def elaborateSource (p : SourceProgram) : ElaboratedProgram := ⟨elabProgram p.core⟩

mutual
/-- Erasure preserves every place occurring in source. -/
theorem stripPlace_source (p : Place) (h : p.sourceSyntax = true) : stripPlace p = p := by
  match p with
  | .var _ => rfl
  | .field _ _ | .index _ _ | .transferred _ | .deref .. =>
    simp [Place.sourceSyntax] at h
    simp [stripPlace, stripPlace_source, stripExpr_source, *]
termination_by structural p

/-- Erasure preserves every expression occurring in source. -/
theorem stripExpr_source (e : Expr) (h : e.sourceSyntax = true) : stripExpr e = e := by
  match e with
  | .int _ | .bool _ | .str _ | .funRef _ => rfl
  | .withDrops .. | .temp .. => simp [Expr.sourceSyntax] at h
  | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .method .. | .call ..
    | .list .. | .listInit .. | .callValue .. =>
    simp [Expr.sourceSyntax] at h
    simp [stripExpr, stripPlace_source, stripExpr_source, stripExprs_source, *]
termination_by structural e

/-- Erasure preserves every operand in a source argument list. -/
theorem stripExprs_source (es : List Expr) (h : sourceOperands es = true) : stripExprs es = es := by
  match es with
  | [] => rfl
  | _ :: _ =>
    simp [sourceOperands] at h
    simp [stripExprs, stripExpr_source, stripExprs_source, *]
termination_by structural es
end

/-- Mapping an operation over an optional operand preserves it if the operation fixes each admitted operand. -/
theorem mapOption_eq_self_of_all {α : Type} {f : α → α} {p : α → Bool} (o : Option α)
    (h : o.all p = true) (fixes : ∀ x, p x = true → f x = x) : o.map f = o := by
  cases o <;> simp_all

/-- Mapping an operation over a list preserves it if the operation fixes each admitted member. -/
theorem mapList_eq_self_of_all {α : Type} {f : α → α} {p : α → Bool} (xs : List α)
    (h : xs.all p = true) (fixes : ∀ x, p x = true → f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp_all

mutual
/-- Each source statement survives erasure as a single statement. -/
theorem stripStmt_source (s : Stmt) (h : s.sourceSyntax = true) : stripStmt s = [s] := by
  match s with
  | .drop _ | .dropIfPresent _ => simp [Stmt.sourceSyntax] at h
  | .pass | .loopExit _ => rfl
  | .decl _ _ _ =>
    simp [Stmt.sourceSyntax] at h
    simp [stripStmt, h.1.1, mapOption_eq_self_of_all _ h.2 stripExpr_source]
  | .ret _ =>
    simp [Stmt.sourceSyntax] at h
    simp [stripStmt, mapOption_eq_self_of_all _ h stripExpr_source]
  | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _
    | .ifElse .. | .whileLoop .. =>
    simp [Stmt.sourceSyntax] at h
    simp [stripStmt, stripPlace_source, stripExpr_source, stripExprs_source, stripBlock_source,
      *]
termination_by structural s

/-- Erasure preserves blocks of source statements, including nested blocks. -/
theorem stripBlock_source (b : List Stmt) (h : sourceBlock b = true) : stripBlock b = b := by
  match b with
  | [] => rfl
  | _ :: _ =>
    simp [sourceBlock] at h
    simp [stripBlock, stripStmt_source, stripBlock_source, *]
termination_by structural b
end

/-- Erasure preserves every declaration with a source function body. -/
theorem stripFun_source (fd : FunDecl) (h : fd.sourceSyntax = true) : stripFun fd = fd := by
  simp [FunDecl.sourceSyntax] at h
  simp [stripFun, stripBlock_source _ h.2]

/-- Erasure preserves a struct whose member bodies all belong to source. -/
theorem stripStruct_source (sd : StructDecl) (h : sd.sourceSyntax = true) :
    stripStruct sd = sd := by
  simp only [StructDecl.sourceSyntax, Bool.and_eq_true] at h
  simp [stripStruct, mapOption_eq_self_of_all _ h.1.1.1.2 stripFun_source,
    mapOption_eq_self_of_all _ h.1.1.2 stripBlock_source, mapList_eq_self_of_all _ h.1.2 stripFun_source]

/-- Erasing a source program's elaboration recovers all its original
declarations, operands and statements, in their original order. -/
theorem stripProgram_elaborateSource (p : SourceProgram) :
    stripProgram (elaborateSource p).core = p.core := by
  rw [elaborateSource, stripProgram_elabProgram]
  have h := p.source
  simp only [Program.IsSource, Bool.and_eq_true] at h
  simp [stripProgram, mapList_eq_self_of_all _ h.1 stripFun_source, mapList_eq_self_of_all _ h.2 stripStruct_source]

end MojoGrimoire.Elab
