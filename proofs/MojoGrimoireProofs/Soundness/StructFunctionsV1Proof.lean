import MojoGrimoireProofs.Soundness.StructFunctionsV1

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
theorem expr_ops {prog : Program} {P : List (Name × Ty)} (source : ShapeAt prog P) :
    (e : Expr) → expr prog P e = true → sourceExpr prog e = true → opExpr prog P e = true
  | .call f args, h, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [expr, opExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, opFree_of_source h.1.2 calls.1⟩, arguments_ops source args _ (source.callee calls.1) h.2 calls.2⟩
  | .unary _ a, h, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [opExpr, Bool.and_eq_true]
    exact ⟨calls.1, expr_ops source a (by simpa only [expr] using h) calls.2⟩
  | .binary _ a b, h, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [expr, Bool.and_eq_true] at h
    simp [opExpr, expr_ops source a h.1 calls.1, expr_ops source b h.2 calls.2]
  | .place (.var _), h, _ => by simpa only [expr, opExpr] using h
  | .place (.field ..), h, _ => by simpa only [expr, opExpr, readsField_eq source] using h
  | .int _, _, _ | .bool _, _, _ => by simp [opExpr]
  | .place (.index ..), h, _ | .place (.transferred _), h, _ | .place (.deref ..), h, _ | .num _, h, _ | .str _, h, _
  | .transfer _, h, _ | .copy _, h, _ | .method .., h, _ | .list .., h, _ | .listInit .., h, _ | .withDrops .., h, _
  | .temp .., h, _ | .funRef _, h, _ | .callValue .., h, _ => by
    simp [expr, readsField] at h

theorem argument_ops {prog : Program} {P : List (Name × Ty)} (source : ShapeAt prog P) :
    (e : Expr) → argument prog P e = true → sourceExpr prog e = true → opArg prog P e = true
  | .call f args, h, calls => by
    simp only [sourceExpr, Bool.and_eq_true] at calls
    simp only [argument, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨unbound, free | ctor⟩, argsOk⟩ := h
    · apply opArg_of_expr
      simp only [opExpr, Bool.and_eq_true]
      exact ⟨⟨unbound, opFree_of_source free calls.1⟩, arguments_ops source args _ (source.callee calls.1) argsOk calls.2⟩
    · simp only [opArg, constructorCall_ops source.toSourceShape calls.1 ctor, ite_true, Bool.and_eq_true]
      exact ⟨⟨unbound, arguments_ops source args _ (source.callee calls.1) argsOk calls.2⟩, noElement argsOk⟩
  | .int _, h, calls | .bool _, h, calls | .str _, h, calls | .place _, h, calls | .transfer _, h, calls
  | .copy _, h, calls | .method .., h, calls | .unary .., h, calls | .binary .., h, calls | .list .., h, calls
  | .listInit .., h, calls | .withDrops .., h, calls | .temp .., h, calls | .num _, h, calls | .funRef _, h, calls
  | .callValue .., h, calls =>
    opArg_of_expr (expr_ops source _ (by simpa only [argument] using h) calls)

theorem arguments_ops {prog : Program} {P : List (Name × Ty)} (source : ShapeAt prog P) :
    (args : List Expr) → (ps : List Param) → (∀ p ∈ ps, ownType p.ty = true) → arguments prog P args ps = true →
      sourceExprs prog args = true → opActuals prog P args ps = true
  | [], _, _, _, _ => by simp [opActuals]
  | a :: rest, ps, own, h, calls => by
    have head : ps.head?.any (structParam prog) = ps.head?.any (Soundness.structParam prog) := by
      cases ps with
      | nil => rfl
      | cons p _ => exact structParam_eq prog (own p (.head _))
    simp only [sourceExprs, Bool.and_eq_true] at calls
    simp only [arguments, opActuals, Bool.and_eq_true, Bool.or_eq_true, borrow_eq source, head] at h ⊢
    exact ⟨h.1.imp_left (argument_ops source a · calls.1), arguments_ops source rest _ (fun p mem => own p (List.mem_of_mem_tail mem)) h.2 calls.2⟩
end

mutual
theorem argument_uses {prog L P} (source : ShapeAt prog P) :
    (e : Expr) → argument prog P e = true → avoids prog L e = true → opListUses prog L [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.field ..), _, _ => by simp [opListUses]
  | .place (.var _), _, avoid => by simpa [opListUses, avoids] using avoid
  | .call f args, h, avoid => by
    simp only [argument, Bool.and_eq_true] at h
    simp only [avoids, opListUses, opBuiltinLen, Bool.or_eq_true, Bool.and_eq_true] at avoid ⊢
    exact avoid.imp_right fun items => ⟨opNoElemMut_noElem (noIndex h.2), arguments_uses source args _ h.2 items⟩
  | .unary _ a, h, avoid => by
    simp only [argument, expr, avoids] at h avoid
    simpa only [opListUses] using argument_uses source a (argument_of_expr h) avoid
  | .binary _ a b, h, avoid => by
    simp only [argument, expr, avoids, Bool.and_eq_true] at h avoid
    simp [opListUses, argument_uses source a (argument_of_expr h.1) avoid.1,
      argument_uses source b (argument_of_expr h.2) avoid.2]
  | .place (.index ..), h, _ | .place (.transferred _), h, _ | .str _, h, _ | .transfer _, h, _
  | .copy _, h, _ | .method .., h, _ | .list .., h, _ | .listInit .., h, _ | .withDrops .., h, _
  | .temp .., h, _ | .place (.deref ..), h, _ | .num _, h, _ | .funRef _, h, _ | .callValue .., h, _ => by
    simp [argument, expr, readsField] at h

theorem arguments_uses {prog L P} (source : ShapeAt prog P) :
    (args : List Expr) → (ps : List Param) → arguments prog P args ps = true → avoidsList prog L args = true →
      opListUsesArgs prog L [] args = true
  | [], _, _, _ => by simp [opListUsesArgs]
  | a :: rest, ps, h, avoid => by
    simp only [arguments, avoidsList, Bool.and_eq_true, Bool.or_eq_true] at h avoid
    simp only [opListUsesArgs, Bool.and_eq_true]
    refine ⟨?_, arguments_uses source rest _ h.2 avoid.2⟩
    rcases h.1 with arg | ⟨_, forwarded⟩
    · exact argument_uses source a arg avoid.1
    rw [borrow_eq source] at forwarded
    obtain ⟨p, x, t, S, rfl, root, _⟩ := forwardPlace_parts forwarded
    cases p <;> simp_all [opListUses, avoids, placeRoot]
end

theorem operand {prog L P e} (source : ShapeAt prog P) (h : expr prog P e = true) (avoid : avoids prog L e = true)
    (calls : sourceExpr prog e = true) : opExpr prog P e = true ∧ opListUses prog L [] e = true :=
  ⟨expr_ops source e h calls, argument_uses source e (argument_of_expr h) avoid⟩

mutual
theorem stmt_ops {prog : Program} {P : List (Name × Ty)} (source : ShapeAt prog P) (L : List Name) :
    (s : Stmt) → stmt prog L P s = true → sourceStmt prog s = true → opStmt prog L [] P s = true
  | .pass, _, _ | .ret none, _, _ => rfl
  | .expr (.call f args), h, calls => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.or_eq_true, Bool.and_eq_true]
    exact .inl (operand source h.1 h.2 (by simpa only [sourceStmt] using calls))
  | .ret (some e), h, calls => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact operand source h.1 h.2 (by simpa only [sourceStmt] using calls)
  | .decl x t init, h, calls => by
    simp only [sourceStmt] at calls
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    refine ⟨⟨h.1, by simp⟩, ?_⟩
    by_cases list : L.contains x = true
    · simp only [list, ite_true, Bool.and_eq_true] at h ⊢
      obtain ⟨u, es, rfl, rfl, elem, -, -⟩ := listInit_parts h.2.1.1
      have fields := List.all_eq_true.mp h.2.2
      have avoid := avoids_list (by simpa using h.2.1.2)
      simp only [Option.all_some, sourceExpr, sourceExprs_eq_all, List.all_eq_true] at calls
      apply Bool.or_eq_true_iff.mpr
      left
      simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨elem, trivial⟩, fun e mem => operand source (fields e mem) (avoid e mem) (calls e mem)⟩
    · simp only [list, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.2.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h calls ⊢
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr (operand source h.2.2.1 h.2.2.2 calls)))
  | .assign (.var x) e, h, calls => by
    simp only [sourceStmt, Bool.and_eq_true] at calls
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨h.1.1, Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr (operand source h.1.2 h.2 calls.2)))⟩
  | .print args, h, calls => by
    simp only [sourceStmt, sourceExprs_eq_all, List.all_eq_true] at calls
    simp only [stmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    intro e he
    obtain ⟨shape, uses⟩ := operand source (h e he).1 (h e he).2 (calls e he)
    exact ⟨opPrintExpr_iff.mpr (.inl shape), uses⟩
  | .ifElse c yes no, h, calls => by
    simp only [sourceStmt, Bool.and_eq_true] at calls
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨⟨operand source h.1.1.1 h.1.1.2 calls.1.1,
      block_ops source L yes h.1.2 calls.1.2⟩, block_ops source L no h.2 calls.2⟩
  | .whileLoop c body, h, calls => by
    simp only [sourceStmt, Bool.and_eq_true] at calls
    simp only [stmt, Bool.and_eq_true] at h
    simp only [opStmt, Bool.and_eq_true]
    exact ⟨operand source h.1.1 h.1.2 calls.1, block_ops source L body h.2 calls.2⟩
  | .expr (.int _), h, _ | .expr (.bool _), h, _ | .expr (.str _), h, _ | .expr (.place _), h, _
  | .expr (.transfer _), h, _ | .expr (.copy _), h, _ | .expr (.method ..), h, _ | .expr (.unary ..), h, _
  | .expr (.binary ..), h, _ | .expr (.list ..), h, _ | .expr (.listInit ..), h, _
  | .expr (.withDrops ..), h, _ | .expr (.temp ..), h, _ | .expr (.num _), h, _ | .expr (.funRef _), h, _
  | .expr (.callValue ..), h, _
  | .assign (.field ..) _, h, _ | .assign (.index ..) _, h, _ | .assign (.transferred _) _, h, _
  | .assign (.deref ..) _, h, _
  | .refDecl .., h, _ | .discard _, h, _ | .drop _, h, _ | .dropIfPresent _, h, _ | .loopExit _, h, _ => by
    simp [stmt] at h

theorem block_ops {prog : Program} {P : List (Name × Ty)} (source : ShapeAt prog P) (L : List Name) :
    (body : List Stmt) → block prog L P body = true → sourceBlock prog body = true → opBlock prog L [] P body = true
  | [], _, _ => rfl
  | s :: rest, h, calls => by
    simp only [sourceBlock, Bool.and_eq_true] at calls
    simp only [block, Bool.and_eq_true] at h
    simp only [opBlock, Bool.and_eq_true]
    exact ⟨stmt_ops source L s h.1 calls.1, block_ops source L rest h.2 calls.2⟩
end

/-- Every program in the public fragment is in the shared proof grammar. -/
theorem ops {prog : Program} (h : StructFunctions.v1 prog) (source : SourceShape prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_, source.errors, source.origins⟩
  have fn := h.2 fd mem
  have own := source.types fd mem
  have sameParams := structParams_eq (prog := prog) own
  have atFun : ShapeAt prog (Soundness.structParams prog fd) :=
    { source with own := fun x t named => ownLookup own named }
  simp only [function, Bool.and_eq_true, sameParams, List.all_eq_true] at fn
  have ops := block_ops atFun _ fd.body fn.2 (source.funs fd mem)
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, refs, List.contains_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨fun p here => by rw [← structParam_eq prog (own p here)]; exact fn.1.1.1 p here, fn.1.1.2⟩, fn.1.2⟩, ops⟩

end StructFunctions.v1

/-- Every public program also belongs to the shared proof grammar. -/
theorem StructFunctions.ops {prog : Program} (h : StructFunctions prog) (source : SourceShape prog) :
    OpFunctions prog :=
  StructFunctions.v1.ops h source

end MojoGrimoire.Soundness
