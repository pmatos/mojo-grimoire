import MojoGrimoireProofs.Soundness.StructInitializerV1

/-!
The first widening of `StructFunctions`. Calls may forward struct borrows
or use constructors with explicit initializers. This grammar retains the
original restrictions on scalar statements and list literals. Neither
inclusion depends on a program passing validation.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace StructFunctions.v1

theorem constructorCall_ops {prog f} (h : constructorCall prog f = true) : constructs prog f = true := by
  simp only [constructorCall, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨keys, sd, found, reg, init⟩ := h
  simp only [constructs, Bool.and_eq_true, Option.any_eq_true]
  refine ⟨keys, sd, found, reg, ?_⟩
  cases eq : sd.init <;> rw [eq] at init
  · exact init
  · exact eligible_ops init

mutual
theorem expr_of_field (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldExpr prog P e = true → expr prog P e = true
  | .call f args, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp only [expr, Bool.and_eq_true]
    exact ⟨h.1, arguments_of_field prog P args h.2 _⟩
  | .unary _ a, h => by simpa only [expr] using expr_of_field prog P a (by simpa only [fieldExpr] using h)
  | .binary _ a b, h => by
    simp only [fieldExpr, Bool.and_eq_true] at h
    simp [expr, expr_of_field prog P a h.1, expr_of_field prog P b h.2]
  | .int _, _ | .bool _, _ => by simp [expr]
  | .place (.var _), h | .place (.field ..), h | .place (.index ..), h | .place (.transferred _), h
  | .str _, h | .transfer _, h | .copy _, h | .method .., h
  | .list .., h | .listInit .., h | .withDrops .., h | .temp .., h => by simpa only [fieldExpr, expr] using h

theorem argument_of_field (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → fieldArg prog P e = true → argument prog P e = true
  | .call f args, h => by
    simp only [fieldArg] at h
    split at h
    · rename_i ctor
      simp only [Bool.and_eq_true] at h
      simp [argument, h.1, constructorCall_of_fieldwise ctor, arguments_of_field prog P args h.2]
    · exact argument_of_expr (expr_of_field prog P _ h)
  | .int _, h | .bool _, h | .str _, h | .place _, h | .transfer _, h | .copy _, h
  | .method .., h | .unary .., h | .binary .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h =>
    argument_of_expr (expr_of_field prog P _ (by simpa only [fieldArg] using h))

theorem arguments_of_field (prog : Program) (P : List (Name × Ty)) :
    (args : List Expr) → fieldArgs prog P args = true → ∀ ps, arguments prog P args ps = true
  | [], _, _ => by simp [arguments]
  | a :: rest, h, ps => by
    simp only [fieldArgs, Bool.and_eq_true] at h
    simp [arguments, argument_of_field prog P a h.1, arguments_of_field prog P rest h.2]
end

mutual
theorem stmt_of_struct (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (s : Stmt) → structStmt prog L P s = true → stmt prog L P s = true
  | .decl x t init, h => by
    simp only [structStmt, stmt, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    by_cases named : L.contains x = true
    · simp only [named, ite_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨h.2.1, fun e mem => expr_of_field _ _ e (h.2.2 e mem)⟩
    · simp only [named, Bool.false_eq_true, ite_false, Bool.and_eq_true, Option.all_eq_true] at h ⊢
      exact ⟨h.2.1, fun e eq => ⟨expr_of_field _ _ e (h.2.2 e eq).1, (h.2.2 e eq).2⟩⟩
  | .print args, h => by
    simp only [structStmt, stmt, List.all_eq_true, Bool.and_eq_true] at h ⊢
    exact fun e mem => ⟨expr_of_field _ _ e (h e mem).1, (h e mem).2⟩
  | .ifElse c yes no, h => by
    simp only [structStmt, stmt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨expr_of_field _ _ _ h.1.1.1, h.1.1.2⟩, block_of_struct prog L P yes h.1.2⟩,
      block_of_struct prog L P no h.2⟩
  | .whileLoop c loop, h => by
    simp only [structStmt, stmt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨expr_of_field _ _ _ h.1.1, h.1.2⟩, block_of_struct prog L P loop h.2⟩
  | .expr e, h => by cases e <;> simp [structStmt, stmt] at * <;> grind [expr_of_field]
  | .assign p e, h => by cases p <;> simp [structStmt, stmt] at * <;> grind [expr_of_field]
  | .ret (some e), h => by simp [structStmt, stmt] at * <;> grind [expr_of_field]
  | .pass, h | .ret none, h | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h
  | .loopExit _, h => h

theorem block_of_struct (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (b : List Stmt) → structBlock prog L P b = true → block prog L P b = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [structBlock, Bool.and_eq_true] at h
    simp [block, stmt_of_struct prog L P s h.1, block_of_struct prog L P rest h.2]
end

end StructFunctions.v1

/-- Every program in the original fieldwise fragment remains covered. -/
theorem StructFunctions.fieldwise.included : ∀ prog, StructFunctions.fieldwise prog → StructFunctions prog := by
  intro prog h
  show StructFunctions.v1 prog
  refine ⟨h.1, fun fd mem => ?_⟩
  have fn := h.2 fd mem
  simp only [StructFunctions.structFun, StructFunctions.v1.function, Bool.and_eq_true] at fn ⊢
  exact ⟨fn.1, StructFunctions.v1.block_of_struct _ _ _ _ fn.2⟩

end MojoGrimoire.Soundness
