import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.SourceShape

/-!
The fragments of scalar functions and of list locals are part of the proof's
grammar (`OpFunctions`), for a program that meets the conditions of
`SourceShape`: a call of such a fragment names a function that a program can
write.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

mutual
/-- A scalar expression whose calls run no code of a struct is an
expression of the fragment in a function with no struct parameters. -/
theorem opExpr_of_scalar {prog : Program} : (e : Expr) → scalarExpr e = true →
    callsFree prog e = true → sourceExpr prog e = true → opExpr prog [] e = true
  | .int _, _, _, _ | .bool _, _, _, _ | .place (.var _), _, _, _ => by simp [opExpr]
  | .call f args, scalar, free, source => by
    simp only [callsFree, Bool.and_eq_true] at free
    simp only [sourceExpr, Bool.and_eq_true] at source
    simp [opExpr, opFree_of_source free.1 source.1, List.lookup,
      opActuals_of_args (opArgs_of_scalar args (scalarCall_args scalar) free.2 source.2)]
  | .unary op a, scalar, free, source => by
    simp only [sourceExpr, Bool.and_eq_true] at source
    have arg : scalarExpr a = true := by
      cases op <;> first | cases scalar; done | simpa [scalarExpr] using scalar
    have operand := opExpr_of_scalar a arg (by simpa [callsFree] using free) source.2
    cases op <;> first | cases scalar; done | simpa [opExpr, noCast] using operand
  | .binary _ a b, scalar, free, source => by
    simp only [scalarExpr, Bool.and_eq_true] at scalar
    simp only [callsFree, Bool.and_eq_true] at free
    simp only [sourceExpr, Bool.and_eq_true] at source
    simp [opExpr, opExpr_of_scalar a scalar.1.2 free.1 source.1, opExpr_of_scalar b scalar.2 free.2 source.2]
  | .num _, scalar, _, _ | .str _, scalar, _, _ | .place (.field ..), scalar, _, _
  | .place (.index ..), scalar, _, _ | .place (.transferred _), scalar, _, _
  | .place (.deref ..), scalar, _, _ | .transfer _, scalar, _, _ | .copy _, scalar, _, _
  | .method .., scalar, _, _ | .list .., scalar, _, _ | .listInit .., scalar, _, _
  | .withDrops .., scalar, _, _ | .temp .., scalar, _, _ | .funRef _, scalar, _, _
  | .callValue .., scalar, _, _ => by
    simp [scalarExpr] at scalar

/-- Scalar arguments whose calls run no code of a struct are arguments of
the fragment in a function with no struct parameters. -/
theorem opArgs_of_scalar {prog : Program} : (args : List Expr) → scalarArgs args = true →
    callsFreeArgs prog args = true → sourceExprs prog args = true → opArgs prog [] args = true
  | [], _, _, _ => by simp [opArgs]
  | a :: rest, scalar, free, source => by
    simp only [sourceExprs, Bool.and_eq_true] at source
    simp only [scalarArgs, Bool.and_eq_true] at scalar
    simp only [callsFreeArgs, Bool.and_eq_true] at free
    simp [opArgs, opArg_of_expr (opExpr_of_scalar a scalar.1 free.1 source.1),
      opArgs_of_scalar rest scalar.2 free.2 source.2]
end

mutual
/-- A scalar expression that avoids naming list locals except in the
library's `len` uses them within the shared operand grammar. -/
theorem opListUses_of_scalar {prog : Program} {L : List Name} : ∀ (e : Expr),
    scalarExpr e = true → avoids prog L e = true → opListUses prog L [] e = true
  | .int _, _, _ | .bool _, _, _ => rfl
  | .place (.var _), _, avoid => by simpa [opListUses, avoids] using avoid
  | .call f args, scalar, avoid => by
    simp only [avoids, Bool.or_eq_true] at avoid
    simp only [opListUses, Bool.or_eq_true]
    rcases avoid with len | elems
    · exact .inl len
    · simp [opNoElemMut_scalar (scalarCall_args scalar), opListUsesArgs_of_scalar args (scalarCall_args scalar) elems]
  | .unary op a, scalar, avoid => by
    have arg : scalarExpr a = true := by cases op <;> first | (cases scalar; done) | simpa [scalarExpr] using scalar
    simpa [opListUses] using opListUses_of_scalar a arg (by simpa [avoids] using avoid)
  | .binary op a b, scalar, avoid => by
    simp only [scalarExpr, avoids, Bool.and_eq_true] at scalar avoid
    simp [opListUses, opListUses_of_scalar a scalar.1.2 avoid.1, opListUses_of_scalar b scalar.2 avoid.2]
  | .num _, scalar, _ | .str _, scalar, _ | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .place (.deref ..), scalar, _ | .transfer _, scalar, _
  | .copy _, scalar, _ | .method .., scalar, _ | .list .., scalar, _ | .listInit .., scalar, _
  | .withDrops .., scalar, _ | .temp .., scalar, _ | .funRef _, scalar, _ | .callValue .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Arguments of the scalar grammar that avoid list locals also use them
within the shared operand grammar. -/
theorem opListUsesArgs_of_scalar {prog : Program} {L : List Name} : ∀ (args : List Expr),
    scalarArgs args = true → avoidsList prog L args = true → opListUsesArgs prog L [] args = true
  | [], _, _ => rfl
  | a :: args, scalar, avoid => by
    simp only [scalarArgs, avoidsList, Bool.and_eq_true] at scalar avoid
    simp [opListUsesArgs, opListUses_of_scalar a scalar.1 avoid.1, opListUsesArgs_of_scalar args scalar.2 avoid.2]
end

mutual
/-- A statement of the first version of the fragment of list locals whose
calls run no code of a struct is a statement of this fragment with no
struct parameters. -/
theorem opStmt_of_list (prog : Program) (L : List Name) : ∀ s : Stmt, listStmt prog L s = true →
    stmtFree prog s = true → sourceStmt prog s = true → opStmt prog L [] [] s = true
  | .pass, _, _, _ | .ret none, _, _, _ => by simp [opStmt]
  | .expr (.call f args), h, free, source => by
    simp only [sourceStmt] at source
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free source, opListUses_of_scalar _ h.1 h.2]
  | .ret (some e), h, free, source => by
    simp only [sourceStmt] at source
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free source, opListUses_of_scalar _ h.1 h.2]
  | .decl x t init, h, free, source => by
    simp only [sourceStmt] at source
    simp only [listStmt] at h
    simp only [stmtFree] at free
    simp only [opStmt, List.lookup, Option.isNone_none, Bool.true_and, List.contains_nil, Bool.not_false]
    by_cases hx : L.contains x = true
    · simp only [hx, ite_true, Bool.and_eq_true] at h ⊢
      apply Bool.or_eq_true_iff.mpr
      left
      obtain ⟨u, es, rfl, rfl, elem, elems, frees⟩ := listInit_parts h.1
      simp only [Option.all_some, sourceExpr, sourceExprs_eq_all, List.all_eq_true] at source
      simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨elem, trivial⟩, fun e mem => ⟨opExpr_of_scalar e (elems e mem) (frees e mem) (source e mem),
        opListUses_of_scalar e (elems e mem) (avoids_list (by simpa using h.2) e mem)⟩⟩
    · simp only [hx, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h free source ⊢
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr
          ⟨opExpr_of_scalar e h.2.1 free source, opListUses_of_scalar e h.2.1 h.2.2⟩))
  | .assign (.var x) e, h, free, source => by
    simp only [sourceStmt, sourceExpr, Bool.true_and] at source
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free source, opListUses_of_scalar _ h.1 h.2, List.lookup]
  | .print args, h, free, source => by
    simp only [sourceStmt, sourceExprs_eq_all, List.all_eq_true] at source
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [stmtFree, List.all_eq_true] at free
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    exact fun e mem => ⟨opPrintExpr_iff.mpr (.inl (opExpr_of_scalar e (h e mem).1 (free e mem) (source e mem))),
      opListUses_of_scalar e (h e mem).1 (h e mem).2⟩
  | .ifElse c yes no, h, free, source => by
    simp only [sourceStmt, Bool.and_eq_true] at source
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1.1 free.1.1 source.1.1, opListUses_of_scalar _ h.1.1.1 h.1.1.2,
      opBlock_of_list prog L yes h.1.2 free.1.2 source.1.2, opBlock_of_list prog L no h.2 free.2 source.2]
  | .whileLoop c body, h, free, source => by
    simp only [sourceStmt, Bool.and_eq_true] at source
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1 free.1 source.1, opListUses_of_scalar _ h.1.1 h.1.2,
      opBlock_of_list prog L body h.2 free.2 source.2]
  | .expr (.int _), h, _, _ | .expr (.num _), h, _, _ | .expr (.bool _), h, _, _ | .expr (.str _), h, _, _
  | .expr (.place _), h, _, _ | .expr (.transfer _), h, _, _ | .expr (.copy _), h, _, _
  | .expr (.method ..), h, _, _ | .expr (.unary ..), h, _, _ | .expr (.binary ..), h, _, _
  | .expr (.list ..), h, _, _ | .expr (.listInit ..), h, _, _ | .expr (.withDrops ..), h, _, _
  | .expr (.temp ..), h, _, _ | .expr (.funRef _), h, _, _ | .expr (.callValue ..), h, _, _
  | .assign (.field ..) _, h, _, _ | .assign (.index ..) _, h, _, _ | .assign (.transferred _) _, h, _, _
  | .assign (.deref ..) _, h, _, _ | .refDecl .., h, _, _ | .discard _, h, _, _ | .drop _, h, _, _
  | .dropIfPresent _, h, _, _ | .loopExit _, h, _, _ => by
    simp [listStmt] at h

/-- A block of the first version of the fragment of list locals whose
calls run no code of a struct is a block of this fragment with no struct
parameters. -/
theorem opBlock_of_list (prog : Program) (L : List Name) : ∀ b : List Stmt, listBlock prog L b = true →
    blockFree prog b = true → sourceBlock prog b = true → opBlock prog L [] [] b = true
  | [], _, _, _ => by simp [opBlock]
  | s :: rest, h, free, source => by
    simp only [sourceBlock, Bool.and_eq_true] at source
    simp only [listBlock, Bool.and_eq_true] at h
    simp only [blockFree, Bool.and_eq_true] at free
    simp [opBlock, opStmt_of_list prog L s h.1 free.1 source.1, opBlock_of_list prog L rest h.2 free.2 source.2]
end


/-- A program of the first version of the fragment of list locals that
meets the conditions of `SourceShape` is a program of this fragment. -/
theorem ListFunctions.v1.ops {prog : Program} (h : ListFunctions.v1 prog)
    (source : SourceShape prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_, source.errors, source.origins⟩
  obtain ⟨list, free⟩ := h.2 fd mem
  obtain ⟨params, out, origin, body⟩ := listFun_parts list
  have none := structParams_scalar (prog := prog) params
  have result : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool := by
    simp only [listFun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at list
    rcases list.1.1.2 with (r | r) | r <;> simp [r]
  have ops := opBlock_of_list prog _ _ body free (source.funs fd mem)
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, none, refs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true']
  refine ⟨⟨⟨fun prm mem => ⟨⟨.inl (params prm mem), ?_⟩, by simp⟩, ?_⟩, origin⟩, ops⟩
  · simpa using out prm mem
  · rcases result with r | r | r <;> simp [r]

end MojoGrimoire.Soundness
