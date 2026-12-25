import MojoGrimoireProofs.Soundness.ListFragmentV2
import MojoGrimoireProofs.Soundness.ScalarFunctions
import MojoGrimoireProofs.Soundness.SourceFragments

/-!
Soundness of the second version of the fragment of functions with list
locals, `ListFunctions.v2`: reading and changing the elements of a list
local. Its grammar is independent of the internal proof grammar
`OpFunctions`, and the inclusion proof below connects the two: each
expression, statement and block of the fragment is one of the shared
grammar, in a function with no struct parameters and no references.
The shared proof of `OpFunctions` then gives the soundness of the
fragment.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace ListFunctions.v2

/-- The order of the pairs does not change which arguments are required
by a mutable parameter. -/
theorem noElemMut_shared (prog : Program) (f : Name) (args : List Expr) :
    opNoElemMut prog f args = noElemMut prog f args := by
  unfold opNoElemMut noElemMut
  cases findCallee prog f with
  | none => rfl
  | some fd =>
    have swapped : (fd.params.zip args).map Prod.swap = args.zip fd.params := by
      rw [List.map_zip_eq_zipWith, List.zip_eq_zipWith, List.zipWith_comm]
      rfl
    simp only [Option.all_some, noElementMut, ← swapped, List.all_map]
    rfl

mutual

/-- The operand and list-use checks include every scalar expression of
this fragment in a function with no struct parameters and no
references. -/
theorem expr_shared {prog : Program} {L : List Name} :
    ∀ e : Expr, expr prog L e = true → sourceExpr prog e = true →
      opExpr prog [] e = true ∧ opListUses prog L [] e = true
  | .int _, _, _ | .bool _, _, _ => by simp [opExpr, opListUses]
  | .place (.var _), h, _ => ⟨by simp [opExpr, List.lookup], by simpa [opListUses, expr] using h⟩
  | .place (.index (.var x) i), h, source => by
    obtain ⟨named, index⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared i index (by simpa [sourceExpr] using source)
    simp [opExpr, opListUses, List.lookup, List.contains_iff_mem.mp named, shape, uses]
  | .call f args, h, source => by
    simp only [expr, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [sourceExpr, Bool.and_eq_true] at source
    rcases h with ⟨free, len | ⟨mutable, exprsOk⟩⟩
    · have free := opFree_of_source free source.1
      have builtin : opBuiltinLen prog f args = true :=
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr len.1, len.2⟩
      have argsOk : opArgs prog [] args = true := by
        match args, len.2 with
        | [.place (.var _)], _ => simp [opArgs, opArg, opExpr, List.lookup]
      simp [opExpr, opListUses, List.lookup, free, opActuals_of_args argsOk, builtin]
    · have free := opFree_of_source free source.1
      obtain ⟨shape, uses⟩ := exprs_shared args exprsOk source.2
      simp [opExpr, opListUses, List.lookup, free, opActuals_of_args shape, noElemMut_shared, mutable, uses]
  | .unary _ a, h, source => by
    simp only [sourceExpr, Bool.and_eq_true] at source
    simpa [opExpr, opListUses, source.1] using expr_shared a h source.2
  | .binary _ a b, h, source => by
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    simp only [sourceExpr, Bool.and_eq_true] at source
    obtain ⟨s1, u1⟩ := expr_shared a left source.1
    obtain ⟨s2, u2⟩ := expr_shared b right source.2
    simp [opExpr, opListUses, s1, s2, u1, u2]
  | .num _, h, _ | .place (.field ..), h, _ | .place (.index (.index ..) _), h, _
  | .place (.index (.field ..) _), h, _ | .place (.index (.transferred _) _), h, _
  | .place (.index (.deref ..) _), h, _ | .place (.transferred _), h, _ | .place (.deref ..), h, _
  | .str _, h, _ | .transfer _, h, _ | .copy _, h, _ | .method .., h, _ | .list .., h, _
  | .listInit .., h, _ | .withDrops .., h, _ | .temp .., h, _ | .funRef _, h, _ | .callValue .., h, _ => by
    cases h
termination_by structural e => e

/-- The checks apply separately to the operands and to their list uses,
with no struct parameters and no references. -/
theorem exprs_shared {prog : Program} {L : List Name} :
    ∀ es : List Expr, exprs prog L es = true → sourceExprs prog es = true →
      opArgs prog [] es = true ∧ opListUsesArgs prog L [] es = true
  | [], _, _ => ⟨by simp [opArgs], rfl⟩
  | a :: rest, h, source => by
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp h
    simp only [sourceExprs, Bool.and_eq_true] at source
    obtain ⟨shape, uses⟩ := expr_shared a one source.1
    obtain ⟨shapes, allUses⟩ := exprs_shared rest tail source.2
    simp [opArgs, opListUsesArgs, opArg_of_expr shape, shapes, uses, allUses]
termination_by structural es => es

end

/-- An expression of the fragment is an operand of the shared grammar
whose list uses it allows. -/
theorem operand_shared {prog : Program} {L : List Name} {e : Expr} (source : sourceExpr prog e = true)
    (h : expr prog L e = true) :
    (opExpr prog [] e && opListUses prog L [] e) = true :=
  Bool.and_eq_true_iff.mpr (expr_shared e h source)

/-- Each expression of a list of the fragment is an operand of the shared
grammar whose list uses it allows. -/
theorem exprs_shared_all {prog : Program} {L : List Name} {es : List Expr}
    (source : sourceExprs prog es = true) (h : exprs prog L es = true) :
    (es.all fun e => opExpr prog [] e && opListUses prog L [] e) = true := by
  rw [exprs_eq_all, List.all_eq_true] at h
  rw [sourceExprs_eq_all, List.all_eq_true] at source
  rw [List.all_eq_true]
  exact fun e mem => Bool.and_eq_true_iff.mpr (expr_shared e (h e mem) (source e mem))

/-- A `pop` of the fragment is one of the shared grammar. -/
theorem pop_shared {prog : Program} {L : List Name} {e : Expr} (source : sourceExpr prog e = true)
    (h : pop prog L e = true) :
    opListPop prog L [] [] e = true := by
  unfold pop at h
  split at h
  · simpa [opListPop, List.lookup] using h
  · rename_i x i
    obtain ⟨named, exprOk⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared i exprOk (by simpa [sourceExpr, sourceExprs] using source)
    simp [opListPop, List.lookup, List.contains_iff_mem.mp named, shape, uses]
  · cases h

/-- An `append` or a `pop` statement of the fragment is a list change of
the shared grammar. -/
theorem change_shared {prog : Program} {L : List Name} {e : Expr} (source : sourceExpr prog e = true)
    (h : change prog L e = true) :
    opListMutation prog L [] [] e = true := by
  unfold change at h
  split at h
  · rename_i x a
    obtain ⟨named, exprOk⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared a exprOk (by simpa [sourceExpr, sourceExprs] using source)
    simp [opListMutation, List.lookup, List.contains_iff_mem.mp named, shape, uses]
  · unfold opListMutation
    split
    · contradiction
    · exact pop_shared source h

/-- A list literal of the fragment is one of the shared grammar. -/
theorem literal_shared {prog : Program} {L : List Name} {e : Expr} (source : sourceExpr prog e = true)
    (h : literal prog L e = true) :
    opListLiteralValue prog L [] [] e = true := by
  unfold literal at h
  split at h
  · simp only [Bool.and_eq_true] at h
    simp [opListLiteralValue, h.1, exprs_shared_all source h.2]
  · cases h

/-- A list declaration of the fragment, with a literal or with no value,
is one of the shared grammar. -/
theorem listDecl_shared {prog : Program} {L : List Name} {t : Ty} {init : Option Expr}
    (source : init.all (sourceExpr prog) = true) (h : listDecl prog L t init = true) :
    (opListInit prog L [] [] t init || opBlankListDecl t init) = true := by
  unfold listDecl at h
  split at h
  · simpa [opListInit, opBlankListDecl] using h
  · simp only [Bool.and_eq_true] at h
    simp [opListInit, opBlankListDecl, h.1.1, h.1.2, exprs_shared_all (by simpa [sourceExpr] using source) h.2]
  · cases h

mutual

/-- A statement of the fragment is included in the shared statement
rules, with no struct parameters and no references. -/
theorem stmt_shared {prog : Program} {L : List Name} : ∀ s : Stmt, stmt prog L s = true → sourceStmt prog s = true →
    opStmt prog L [] [] s = true
  | .pass, _, _ | .ret none, _, _ => rfl
  | .ret (some e), h, source => by
    obtain ⟨shape, uses⟩ := expr_shared e h source
    simp [opStmt, shape, uses]
  | .expr e, h, source => by
    simpa [opStmt] using (Bool.or_eq_true_iff.mp h).imp (operand_shared source) (change_shared source)
  | .decl x t init, h, source => by
    simp only [sourceStmt] at source
    simp only [stmt] at h
    simp only [opStmt, List.lookup, Option.isNone, List.contains_nil, Bool.not_false, Bool.true_and]
    by_cases named : L.contains x = true
    · simp only [named, ite_true] at h ⊢
      exact listDecl_shared source h
    · simp only [named] at h ⊢
      obtain ⟨ty, value⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨ty, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp value).imp (operand_shared source) (pop_shared source))
  | .assign (.var x) e, h, source => by
    simp only [sourceStmt, sourceExpr, Bool.true_and] at source
    simp only [stmt] at h
    simp only [opStmt, List.lookup, Option.isNone, List.contains_nil, Bool.not_false, Bool.true_and]
    by_cases named : L.contains x = true
    · simp only [named, ite_true] at h ⊢
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp (operand_shared source) (literal_shared source))
    · simp only [named] at h ⊢
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp (operand_shared source) (pop_shared source))
  | .assign (.index (.var x) i) e, h, source => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [sourceStmt, sourceExpr, Bool.and_eq_true] at source
    obtain ⟨⟨named, index⟩, rhs⟩ := h
    obtain ⟨is, iu⟩ := expr_shared i index source.1
    obtain ⟨es, eu⟩ := expr_shared e rhs source.2
    simp [opStmt, List.lookup, List.contains_iff_mem.mp named, is, iu, es, eu]
  | .print args, h, source => by
    simp only [sourceStmt, sourceExprs_eq_all, List.all_eq_true] at source
    simp only [stmt, exprs_eq_all, List.all_eq_true] at h
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    intro e mem
    obtain ⟨shape, uses⟩ := expr_shared e (h e mem) (source e mem)
    exact ⟨opPrintExpr_iff.mpr (.inl shape), uses⟩
  | .ifElse c yes no, h, source => by
    simp only [stmt, Bool.and_eq_true] at h
    simp only [sourceStmt, Bool.and_eq_true] at source
    obtain ⟨⟨cond, y⟩, n⟩ := h
    obtain ⟨shape, uses⟩ := expr_shared c cond source.1.1
    simp [opStmt, shape, uses, block_shared yes y source.1.2, block_shared no n source.2]
  | .whileLoop c body, h, source => by
    simp only [sourceStmt, Bool.and_eq_true] at source
    obtain ⟨cond, b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared c cond source.1
    simp [opStmt, shape, uses, block_shared body b source.2]
  | .assign (.field ..) _, h, _ | .assign (.transferred _) _, h, _ | .assign (.deref ..) _, h, _
  | .assign (.index (.field ..) _) _, h, _ | .assign (.index (.index ..) _) _, h, _
  | .assign (.index (.transferred _) _) _, h, _ | .assign (.index (.deref ..) _) _, h, _
  | .refDecl .., h, _ | .discard _, h, _ | .drop _, h, _ | .dropIfPresent _, h, _ | .loopExit _, h, _ => by cases h
termination_by structural s => s

/-- A block of the fragment is one of the shared grammar. -/
theorem block_shared {prog : Program} {L : List Name} : ∀ body : List Stmt,
    block prog L body = true → sourceBlock prog body = true → opBlock prog L [] [] body = true
  | [], _, _ => rfl
  | s :: rest, h, source => by
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp h
    simp only [sourceBlock, Bool.and_eq_true] at source
    simp [opBlock, stmt_shared s one source.1, block_shared rest tail source.2]
termination_by structural body => body

end

end ListFunctions.v2

/-- The updated list fragment is covered by the shared grammar. -/
theorem ListFunctions.v2.ops {prog : Program} (h : ListFunctions.v2 prog) (source : SourceShape prog) :
    OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_, source.errors, source.origins⟩
  have listed := (h.2 fd mem).1
  simp only [ListFunctions.v2.function, Bool.and_eq_true, List.all_eq_true] at listed
  have noStructParams : structParams prog fd = [] :=
    structParams_scalar fun p here => (listed.1.1.1 p here).1
  have ops := ListFunctions.v2.block_shared fd.body listed.2 (source.funs fd mem)
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, noStructParams, refs,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine ⟨⟨⟨fun prm here => ?_, ?_⟩, listed.1.2⟩, ops⟩
  · obtain ⟨scalar, fresh⟩ := listed.1.1.1 prm here
    exact ⟨.inl scalar, fresh⟩
  · simpa only [Bool.or_eq_true] using listed.1.1.2

end MojoGrimoire.Soundness
