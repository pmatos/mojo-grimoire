import MojoGrimoire.Soundness.StructFunctionsV1

/-!
The first widening of `StructFunctions` fits the shared soundness proof.
A forwarded borrow is an argument at a particular position. It need
not be a scalar operand or a new construction. No argument is a list
element, even when the initializer takes a mutable scalar parameter.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace StructFunctions.v1

theorem noIndex {prog P args ps} (h : arguments prog P args ps = true) :
    ∀ a ∈ args, ∀ p i, a ≠ .place (.index p i) := by
  induction args generalizing ps with
  | nil => simp
  | cons a rest ih =>
    simp only [arguments, Bool.and_eq_true] at h
    rintro e mem p i rfl
    rcases List.mem_cons.mp mem with eq | mem
    · simp [← eq, argument, expr, readsField, borrow, fieldRoot] at h
    · exact ih h.2 _ mem p i rfl

theorem noElement {prog P args ps} (h : arguments prog P args ps = true) :
    noElementMut args ps = true := by
  rw [noElementMut, List.all_eq_true]
  rintro ⟨a, prm⟩ mem
  have ha := noIndex h a (List.of_mem_zip mem).1
  apply Bool.or_eq_true_iff.mpr
  right
  split
  · exact (ha _ _ rfl).elim
  · rfl

mutual
theorem expr_ops (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → expr prog P e = true → opExpr prog P e = true
  | .call f args, h => by
    simp only [expr, opExpr, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, arguments_ops prog P args _ h.2⟩
  | .unary _ a, h => by
    simpa only [opExpr] using expr_ops prog P a (by simpa only [expr] using h)
  | .binary _ a b, h => by
    simp only [expr, Bool.and_eq_true] at h
    simp [opExpr, expr_ops prog P a h.1, expr_ops prog P b h.2]
  | .place (.var _), h | .place (.field ..), h => by simpa only [expr, opExpr, readsField_eq] using h
  | .int _, _ | .bool _, _ => by simp [opExpr]
  | .funRef .., h | .callValue .., h
  | .place (.index ..), h | .place (.transferred _), h | .str _, h | .transfer _, h | .copy _, h
  | .method .., h | .list .., h | .listInit .., h | .withDrops .., h | .temp .., h => by
    simp [expr, readsField] at h

theorem argument_ops (prog : Program) (P : List (Name × Ty)) :
    (e : Expr) → argument prog P e = true → opArg prog P e = true
  | .call f args, h => by
    simp only [argument, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨unbound, free | ctor⟩, argsOk⟩ := h
    · apply opArg_of_expr
      simp only [opExpr, Bool.and_eq_true]
      exact ⟨⟨unbound, free⟩, arguments_ops prog P args _ argsOk⟩
    · simp only [opArg, constructorCall_ops ctor, ite_true, Bool.and_eq_true]
      exact ⟨⟨unbound, arguments_ops prog P args _ argsOk⟩, noElement argsOk⟩
  | .funRef .., h | .callValue .., h
  | .int _, h | .bool _, h | .str _, h | .place _, h | .transfer _, h | .copy _, h
  | .method .., h | .unary .., h | .binary .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h =>
    opArg_of_expr (expr_ops prog P _ (by simpa only [argument] using h))

theorem arguments_ops (prog : Program) (P : List (Name × Ty)) :
    (args : List Expr) → (ps : List Param) → arguments prog P args ps = true → opActuals prog P args ps = true
  | [], _, _ => by simp [opActuals]
  | a :: rest, ps, h => by
    simp only [arguments, opActuals, Bool.and_eq_true, Bool.or_eq_true, borrow_eq] at h ⊢
    exact ⟨h.1.imp_left (argument_ops prog P a), arguments_ops prog P rest _ h.2⟩
end

mutual
theorem argument_uses {prog L P} :
    (e : Expr) → argument prog P e = true → avoids prog L e = true → opListUses prog L [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.field ..), _, _ => by simp [opListUses]
  | .place (.var _), _, avoid => by simpa [opListUses, avoids] using avoid
  | .call f args, h, avoid => by
    simp only [argument, Bool.and_eq_true] at h
    simp only [avoids, opListUses, opBuiltinLen, Bool.or_eq_true, Bool.and_eq_true] at avoid ⊢
    exact avoid.imp_right fun items => ⟨opNoElemMut_noElem (noIndex h.2), arguments_uses args _ h.2 items⟩
  | .unary _ a, h, avoid => by
    simp only [argument, expr, avoids] at h avoid
    simpa only [opListUses] using argument_uses a (argument_of_expr h) avoid
  | .binary _ a b, h, avoid => by
    simp only [argument, expr, avoids, Bool.and_eq_true] at h avoid
    simp [opListUses, argument_uses a (argument_of_expr h.1) avoid.1,
      argument_uses b (argument_of_expr h.2) avoid.2]
  | .funRef .., h, _ | .callValue .., h, _
  | .place (.index ..), h, _ | .place (.transferred _), h, _ | .str _, h, _ | .transfer _, h, _
  | .copy _, h, _ | .method .., h, _ | .list .., h, _ | .listInit .., h, _ | .withDrops .., h, _
  | .temp .., h, _ => by simp [argument, expr, readsField] at h

theorem arguments_uses {prog L P} :
    (args : List Expr) → (ps : List Param) → arguments prog P args ps = true → avoidsList prog L args = true →
      opListUsesArgs prog L [] args = true
  | [], _, _, _ => by simp [opListUsesArgs]
  | a :: rest, ps, h, avoid => by
    simp only [arguments, avoidsList, Bool.and_eq_true, Bool.or_eq_true] at h avoid
    simp only [opListUsesArgs, Bool.and_eq_true]
    refine ⟨?_, arguments_uses rest _ h.2 avoid.2⟩
    rcases h.1 with arg | ⟨_, forwarded⟩
    · exact argument_uses a arg avoid.1
    rw [borrow_eq] at forwarded
    obtain ⟨p, x, t, S, rfl, root, _⟩ := forwardPlace_parts forwarded
    cases p <;> simp_all [opListUses, avoids, placeRoot]
end

theorem operand {prog L P e} (h : expr prog P e = true) (avoid : avoids prog L e = true) :
    opExpr prog P e = true ∧ opListUses prog L [] e = true :=
  ⟨expr_ops prog P e h, argument_uses e (argument_of_expr h) avoid⟩

mutual
theorem stmt_ops (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (s : Stmt) → stmt prog L P s = true → opStmt prog L [] P s = true
  | .pass, _ | .ret none, _ => rfl
  | .expr (.call f args), h => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.or_eq_true, Bool.and_eq_true]
    exact .inl (operand h.1 h.2)
  | .ret (some e), h => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact operand h.1 h.2
  | .decl x t init, h => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    refine ⟨⟨h.1, by simp⟩, ?_⟩
    by_cases list : L.contains x = true
    · simp only [list, ite_true, Bool.and_eq_true] at h ⊢
      obtain ⟨u, es, rfl, rfl, elem, -, -⟩ := listInit_parts h.2.1.1
      have fields := List.all_eq_true.mp h.2.2
      have avoid := avoids_list (by simpa using h.2.1.2)
      apply Bool.or_eq_true_iff.mpr
      left
      simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨elem, trivial⟩, fun e mem => operand (fields e mem) (avoid e mem)⟩
    · simp only [list, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.2.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h ⊢
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr (operand h.2.2.1 h.2.2.2)))
  | .assign (.var x) e, h => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨h.1.1, Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr (operand h.1.2 h.2)))⟩
  | .print args, h => by
    simp only [stmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    intro e he
    obtain ⟨shape, uses⟩ := operand (h e he).1 (h e he).2
    exact ⟨opPrintExpr_iff.mpr (.inl shape), uses⟩
  | .ifElse c yes no, h => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨⟨operand h.1.1.1 h.1.1.2,
      block_ops prog L P yes h.1.2⟩, block_ops prog L P no h.2⟩
  | .whileLoop c body, h => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨operand h.1.1 h.1.2, block_ops prog L P body h.2⟩
  | .expr (.int _), h | .expr (.bool _), h | .expr (.str _), h | .expr (.place _), h
  | .expr (.transfer _), h | .expr (.copy _), h | .expr (.method ..), h | .expr (.unary ..), h
  | .expr (.binary ..), h | .expr (.list ..), h | .expr (.listInit ..), h
  | .expr (.withDrops ..), h | .expr (.temp ..), h
  | .assign (.field ..) _, h | .assign (.index ..) _, h | .assign (.transferred _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by
    simp [stmt] at h

theorem block_ops (prog : Program) (L : List Name) (P : List (Name × Ty)) :
    (body : List Stmt) → block prog L P body = true → opBlock prog L [] P body = true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [block, Bool.and_eq_true] at h
    simp only [opBlock, Bool.and_eq_true]
    exact ⟨stmt_ops prog L P s h.1, block_ops prog L P rest h.2⟩
end

/-- Every program in the public fragment is in the shared proof grammar. -/
theorem ops {prog : Program} (h : StructFunctions.v1 prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_⟩
  have fn := h.2 fd mem
  have sameParam : structParam prog = Soundness.structParam prog := rfl
  have sameParams : structParams prog fd = Soundness.structParams prog fd := rfl
  simp only [function, Bool.and_eq_true, sameParam, sameParams] at fn
  have ops := block_ops prog _ _ fd.body fn.2
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, refs, List.contains_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true]
  exact ⟨fn.1, ops⟩

end StructFunctions.v1

/-- Accepted source programs in the fragment run safely after their one
elaboration, for every amount of fuel. -/
theorem soundStructFunctionsV1 : SoundOnSource StructFunctions.v1 :=
  fun p fragment accepted fuel => runOpFunctions p fragment.ops accepted fuel _

/-- Every public program also belongs to the shared proof grammar. -/
theorem StructFunctions.ops {prog : Program} (h : StructFunctions prog) : OpFunctions prog :=
  StructFunctions.v1.ops h

/-- Accepted source programs of the struct fragment run safely. -/
theorem soundStructFunctions : SoundOnSource StructFunctions :=
  soundStructFunctionsV1

end MojoGrimoire.Soundness
