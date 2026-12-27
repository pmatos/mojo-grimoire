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
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => rfl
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
  | .ifElse c .. =>
    simp [Stmt.sourceSyntax] at h
    have way : wayOf c = none := by
      cases c <;> first | rfl | (simp [Expr.sourceSyntax] at h)
    simp [stripStmt, stripExpr_source, stripBlock_source, *]
  | .discard e =>
    simp only [Stmt.sourceSyntax] at h
    simp only [stripStmt, stripExpr_source e h]
    split
    · simp_all [Expr.sourceSyntax, Place.sourceSyntax]
    · rfl
  | .refDecl .. | .assign .. | .expr _ | .print _
    | .whileLoop .. =>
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

/-- No variable dies at a copy among the operands of source. -/
theorem deathsAmong_source (es : List Expr) (h : sourceOperands es = true) : deathsAmong es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [sourceOperands, Bool.and_eq_true] at h
    have he : e.dyingAfter? = none := by
      cases e <;> first | rfl | simp [Expr.sourceSyntax] at h
    have := ih h.2
    simp only [deathsAmong] at this
    simp [deathsAmong, he, this]

/-- An operand of source has no drops. -/
theorem bareElement_source (e : Expr) (h : e.sourceSyntax = true) : bareElement e = (e, []) := by
  cases e <;> first | rfl | simp [Expr.sourceSyntax] at h

/-- No variable dies at an element read late among the operands of source. -/
theorem lateDeaths_source (es : List Expr) (h : sourceOperands es = true) : lateDeaths es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [sourceOperands, Bool.and_eq_true] at h
    have := ih h.2
    simp only [lateDeaths] at this
    simp [lateDeaths, bareElement_source e h.1, this]

mutual
/-- Reading moves as transfers preserves every place occurring in source. -/
theorem unmovePlace_source (p : Place) (h : p.sourceSyntax = true) : unmovePlace p = p := by
  match p with
  | .var _ => rfl
  | .field _ _ | .index _ _ | .transferred _ | .deref .. =>
    simp [Place.sourceSyntax] at h
    simp [unmovePlace, unmovePlace_source, unmoveExpr_source, *]
termination_by structural p

/-- So does it every expression occurring in source, which holds no move. -/
theorem unmoveExpr_source (e : Expr) (h : e.sourceSyntax = true) : unmoveExpr e = e := by
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => rfl
  | .withDrops .. | .temp .. => simp [Expr.sourceSyntax] at h
  | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .method .. | .call ..
    | .list .. | .listInit .. | .callValue .. =>
    simp [Expr.sourceSyntax] at h
    simp [unmoveExpr, unmovePlace_source, unmoveExpr_source, unmoveExprs_source, deathsAmong_source, dyingOnce, lateDeaths_source,
      bareElement_source, sourceOperands, *]
termination_by structural e

/-- So does it every operand in a source argument list. -/
theorem unmoveExprs_source (es : List Expr) (h : sourceOperands es = true) : unmoveExprs es = es := by
  match es with
  | [] => rfl
  | _ :: _ =>
    simp [sourceOperands] at h
    simp [unmoveExprs, unmoveExpr_source, unmoveExprs_source, bareElement_source, *]
termination_by structural es
end

/-- The target of an assignment in source has no drops. -/
theorem bareTarget_source (p : Place) (h : p.sourceSyntax = true) : bareTarget p = (p, []) := by
  unfold bareTarget
  split
  · simp [Place.sourceSyntax, Expr.sourceSyntax] at h
  · rfl

/-- No variable dies at an element that a statement of source reads late. -/
theorem lateDeathsOf_source (s : Stmt) (h : s.sourceSyntax = true) : lateDeathsOf s = [] := by
  cases s with
  | print es => exact lateDeaths_source es (by simpa [Stmt.sourceSyntax] using h)
  | assign p e =>
    simp [Stmt.sourceSyntax] at h
    simp [lateDeathsOf, unmovePlace_source p h.1, bareTarget_source p h.1]
  | _ => rfl

/-- A source expression holds no copy that is not made. -/
theorem unmade_source_expr (y : Place) {e : Expr} (h : e.sourceSyntax = true) : e.unmade? y = none := by
  cases e <;> first | rfl | simp [Expr.sourceSyntax] at h

/-- So does no source statement make one. -/
theorem unmade_source (s : Stmt) (h : s.sourceSyntax = true) : s.unmade? = none := by
  unfold Stmt.unmade?
  split
  · simp [Stmt.sourceSyntax] at h
    simp [unmade_source_expr _ h.2]
  · simp [Stmt.sourceSyntax] at h
    simp [unmade_source_expr _ h.2]
  · simp [Stmt.sourceSyntax] at h
    simp [unmade_source_expr _ h]
  · rfl

mutual
/-- So does it every source statement. -/
theorem unmoveStmt_source (s : Stmt) (h : s.sourceSyntax = true) : unmoveStmt s = s := by
  match s with
  | .drop _ | .dropIfPresent _ => simp [Stmt.sourceSyntax] at h
  | .pass | .loopExit _ => rfl
  | .decl _ _ _ =>
    simp [Stmt.sourceSyntax] at h
    simp [unmoveStmt, mapOption_eq_self_of_all _ h.2 unmoveExpr_source]
  | .ret _ =>
    simp [Stmt.sourceSyntax] at h
    simp [unmoveStmt, mapOption_eq_self_of_all _ h unmoveExpr_source]
  | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _
    | .ifElse .. | .whileLoop .. =>
    simp [Stmt.sourceSyntax] at h
    simp [unmoveStmt, unmovePlace_source, unmoveExpr_source, unmoveExprs_source,
      unmoveBlock_source, bareTarget_source, *]
termination_by structural s

/-- So does it every block of source statements. -/
theorem unmoveBlock_source (b : List Stmt) (h : sourceBlock b = true) : unmoveBlock b = b := by
  match b with
  | [] => rfl
  | _ :: _ =>
    simp [sourceBlock] at h
    simp [unmoveBlock, unmade_source, lateDeathsOf_source, unmoveStmt_source, unmoveBlock_source, *]
termination_by structural b
end

/-- A source program holds no move, so reading its moves as transfers
leaves it as it is. -/
theorem unmoveProgram_source (p : SourceProgram) : unmoveProgram p.core = p.core := by
  have h := p.source
  simp only [Program.IsSource, Bool.and_eq_true] at h
  have hf : ∀ fd : FunDecl, fd.sourceSyntax = true → unmoveFun fd = fd := by
    intro fd hfd
    simp [FunDecl.sourceSyntax] at hfd
    simp [unmoveFun, unmoveBlock_source _ hfd.2]
  have hs : ∀ sd : StructDecl, sd.sourceSyntax = true → unmoveStruct sd = sd := by
    intro sd hsd
    simp only [StructDecl.sourceSyntax, Bool.and_eq_true] at hsd
    simp [unmoveStruct, mapOption_eq_self_of_all _ hsd.1.1.1.2 hf,
      mapOption_eq_self_of_all _ hsd.1.1.2 unmoveBlock_source, mapList_eq_self_of_all _ hsd.1.2 hf]
  simp [unmoveProgram, mapList_eq_self_of_all _ h.1 hf, mapList_eq_self_of_all _ h.2 hs]

end MojoGrimoire.Elab
