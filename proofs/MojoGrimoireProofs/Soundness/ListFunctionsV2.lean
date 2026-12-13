import MojoGrimoireProofs.Soundness.ListFragmentV2
import MojoGrimoireProofs.Soundness.ScalarFunctions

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
    ∀ e : Expr, expr prog L e = true →
      opExpr prog [] e = true ∧ opListUses prog L [] e = true
  | .int _, _ | .bool _, _ => by simp [opExpr, opListUses]
  | .place (.var _), h => ⟨by simp [opExpr, List.lookup], by simpa [opListUses, expr] using h⟩
  | .place (.index (.var x) i), h => by
    obtain ⟨named, index⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared i index
    simp [opExpr, opListUses, List.lookup, List.contains_iff_mem.mp named, shape, uses]
  | .call f args, h => by
    simp only [expr, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨free, len | ⟨mutable, exprsOk⟩⟩
    · have builtin : opBuiltinLen prog f args = true :=
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr len.1, len.2⟩
      have argsOk : opArgs prog [] args = true := by
        match args, len.2 with
        | [.place (.var _)], _ => simp [opArgs, opArg, opExpr, List.lookup]
      simp [opExpr, opListUses, List.lookup, free, opActuals_of_args argsOk, builtin]
    · obtain ⟨shape, uses⟩ := exprs_shared args exprsOk
      simp [opExpr, opListUses, List.lookup, free, opActuals_of_args shape, noElemMut_shared, mutable, uses]
  | .unary _ a, h => by simpa [opExpr, opListUses] using expr_shared a h
  | .binary _ a b, h => by
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨s1, u1⟩ := expr_shared a left
    obtain ⟨s2, u2⟩ := expr_shared b right
    simp [opExpr, opListUses, s1, s2, u1, u2]
  | .place (.field ..), h | .place (.index (.index ..) _), h | .place (.index (.field ..) _), h
  | .place (.index (.transferred _) _), h | .place (.transferred _), h | .str _, h
  | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h => by
    cases h
termination_by structural e => e

/-- The checks apply separately to the operands and to their list uses,
with no struct parameters and no references. -/
theorem exprs_shared {prog : Program} {L : List Name} :
    ∀ es : List Expr, exprs prog L es = true →
      opArgs prog [] es = true ∧ opListUsesArgs prog L [] es = true
  | [], _ => ⟨by simp [opArgs], rfl⟩
  | a :: rest, h => by
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared a one
    obtain ⟨shapes, allUses⟩ := exprs_shared rest tail
    simp [opArgs, opListUsesArgs, opArg_of_expr shape, shapes, uses, allUses]
termination_by structural es => es

end

/-- An expression of the fragment is an operand of the shared grammar
whose list uses it allows. -/
theorem operand_shared {prog : Program} {L : List Name} {e : Expr} (h : expr prog L e = true) :
    (opExpr prog [] e && opListUses prog L [] e) = true :=
  Bool.and_eq_true_iff.mpr (expr_shared e h)

/-- Each expression of a list of the fragment is an operand of the shared
grammar whose list uses it allows. -/
theorem exprs_shared_all {prog : Program} {L : List Name} {es : List Expr}
    (h : exprs prog L es = true) :
    (es.all fun e => opExpr prog [] e && opListUses prog L [] e) = true := by
  rw [exprs_eq_all, List.all_eq_true] at h
  rw [List.all_eq_true]
  exact fun e mem => Bool.and_eq_true_iff.mpr (expr_shared e (h e mem))

/-- A `pop` of the fragment is one of the shared grammar. -/
theorem pop_shared {prog : Program} {L : List Name} {e : Expr} (h : pop prog L e = true) :
    opListPop prog L [] [] e = true := by
  unfold pop at h
  split at h
  · simpa [opListPop, List.lookup] using h
  · rename_i x i
    obtain ⟨named, exprOk⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared i exprOk
    simp [opListPop, List.lookup, List.contains_iff_mem.mp named, shape, uses]
  · cases h

/-- An `append` or a `pop` statement of the fragment is a list change of
the shared grammar. -/
theorem change_shared {prog : Program} {L : List Name} {e : Expr} (h : change prog L e = true) :
    opListMutation prog L [] [] e = true := by
  unfold change at h
  split at h
  · rename_i x a
    obtain ⟨named, exprOk⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared a exprOk
    simp [opListMutation, List.lookup, List.contains_iff_mem.mp named, shape, uses]
  · unfold opListMutation
    split
    · contradiction
    · exact pop_shared h

/-- A list literal of the fragment is one of the shared grammar. -/
theorem literal_shared {prog : Program} {L : List Name} {e : Expr} (h : literal prog L e = true) :
    opListLiteralValue prog L [] [] e = true := by
  unfold literal at h
  split at h
  · simp only [Bool.and_eq_true] at h
    simp [opListLiteralValue, h.1, exprs_shared_all h.2]
  · cases h

/-- A list declaration of the fragment, with a literal or with no value,
is one of the shared grammar. -/
theorem listDecl_shared {prog : Program} {L : List Name} {t : Ty} {init : Option Expr}
    (h : listDecl prog L t init = true) :
    (opListInit prog L [] [] t init || opBlankListDecl t init) = true := by
  unfold listDecl at h
  split at h
  · simpa [opListInit, opBlankListDecl] using h
  · simp only [Bool.and_eq_true] at h
    simp [opListInit, opBlankListDecl, h.1.1, h.1.2, exprs_shared_all h.2]
  · cases h

mutual

/-- A statement of the fragment is included in the shared statement
rules, with no struct parameters and no references. -/
theorem stmt_shared {prog : Program} {L : List Name} : ∀ s : Stmt, stmt prog L s = true →
    opStmt prog L [] [] s = true
  | .pass, _ | .ret none, _ => rfl
  | .ret (some e), h => by
    obtain ⟨shape, uses⟩ := expr_shared e h
    simp [opStmt, shape, uses]
  | .expr e, h => by
    simpa [opStmt] using (Bool.or_eq_true_iff.mp h).imp operand_shared change_shared
  | .decl x t init, h => by
    simp only [stmt] at h
    simp only [opStmt, List.lookup, Option.isNone, List.contains_nil, Bool.not_false, Bool.true_and]
    by_cases named : L.contains x = true
    · simp only [named, ite_true] at h ⊢
      exact listDecl_shared h
    · simp only [named] at h ⊢
      obtain ⟨ty, value⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨ty, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp value).imp operand_shared pop_shared)
  | .assign (.var x) e, h => by
    simp only [stmt] at h
    simp only [opStmt, List.lookup, Option.isNone, List.contains_nil, Bool.not_false, Bool.true_and]
    by_cases named : L.contains x = true
    · simp only [named, ite_true] at h ⊢
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp operand_shared literal_shared)
    · simp only [named] at h ⊢
      exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp operand_shared pop_shared)
  | .assign (.index (.var x) i) e, h => by
    simp only [stmt, Bool.and_eq_true] at h
    obtain ⟨⟨named, index⟩, rhs⟩ := h
    obtain ⟨is, iu⟩ := expr_shared i index
    obtain ⟨es, eu⟩ := expr_shared e rhs
    simp [opStmt, List.lookup, List.contains_iff_mem.mp named, is, iu, es, eu]
  | .print args, h => by
    simp only [stmt, exprs_eq_all, List.all_eq_true] at h
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    intro e mem
    obtain ⟨shape, uses⟩ := expr_shared e (h e mem)
    exact ⟨opPrintExpr_iff.mpr (.inl shape), uses⟩
  | .ifElse c yes no, h => by
    simp only [stmt, Bool.and_eq_true] at h
    obtain ⟨⟨cond, y⟩, n⟩ := h
    obtain ⟨shape, uses⟩ := expr_shared c cond
    simp [opStmt, shape, uses, block_shared yes y, block_shared no n]
  | .whileLoop c body, h => by
    obtain ⟨cond, b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨shape, uses⟩ := expr_shared c cond
    simp [opStmt, shape, uses, block_shared body b]
  | .assign (.field ..) _, h | .assign (.transferred _) _, h | .assign (.index (.field ..) _) _, h
  | .assign (.index (.index ..) _) _, h | .assign (.index (.transferred _) _) _, h
  | .refDecl .., h | .discard _, h | .drop _, h | .dropIfPresent _, h => by cases h
termination_by structural s => s

/-- A block of the fragment is one of the shared grammar. -/
theorem block_shared {prog : Program} {L : List Name} : ∀ body : List Stmt,
    block prog L body = true → opBlock prog L [] [] body = true
  | [], _ => rfl
  | s :: rest, h => by
    obtain ⟨one, tail⟩ := Bool.and_eq_true_iff.mp h
    simp [opBlock, stmt_shared s one, block_shared rest tail]
termination_by structural body => body

end

end ListFunctions.v2

/-- The updated list fragment is covered by the shared grammar. -/
theorem ListFunctions.v2.ops {prog : Program} (h : ListFunctions.v2 prog) :
    OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_⟩
  have listed := (h.2 fd mem).1
  simp only [ListFunctions.v2.function, Bool.and_eq_true, List.all_eq_true] at listed
  have noStructParams : structParams prog fd = [] :=
    structParams_scalar fun p here => (listed.1.1.1 p here).1
  have ops := ListFunctions.v2.block_shared fd.body listed.2
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, noStructParams, refs,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine ⟨⟨⟨fun prm here => ?_, ?_⟩, listed.1.2⟩, ops⟩
  · obtain ⟨scalar, fresh⟩ := listed.1.1.1 prm here
    exact ⟨.inl scalar, fresh⟩
  · simpa only [Bool.or_eq_true] using listed.1.1.2

/-- The second version of the list-local fragment is sound for every
source program it covers. -/
theorem soundListFunctionsV2 : SoundOnSource ListFunctions.v2 :=
  fun p fragment accepted fuel => runOpFunctions p fragment.ops accepted fuel _

/-- The fragment of functions with list locals is an instance of the
whole-language source soundness statement. -/
theorem soundListFunctions : SoundOnSource ListFunctions :=
  soundListFunctionsV2

end MojoGrimoire.Soundness
