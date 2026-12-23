import MojoGrimoireProofs.Soundness.StructOperands

/-!
The fragment of functions with `read` struct parameters. Its programs are
those of the first version of the fragment of list locals,
`ListFunctions.v1`, with five more forms:

- a function may take `read` parameters of a struct type of the program
  that is not used by value (`structParam`);
- a read of an `Int` or a `Bool` field of such a parameter, `p.f` or
  `p.f.g`, may stand wherever a scalar operand goes (`fieldRead`);
- a construction `S(args)` of a struct passed by reference may be an
  argument of a call or of another construction. It uses fieldwise
  initialization of scalar and struct fields or an eligible explicit
  initializer (`constructs`);
- an element `xs[i]` of a list variable, at any scalar index of the
  fragment, may be read wherever a scalar operand goes but as the argument
  of a `mut` parameter (`opListUses`);
- a list variable may change: it may be declared without a value
  (`opBlankListDecl`), assigned a list literal of scalar elements
  (`opListLiteralValue`), have an element assigned, `xs[i] = e`, have an
  element added by an `xs.append(e)` statement, or have one taken out by
  `xs.pop()` or `xs.pop(i)`, as a statement or as the whole initializer or
  assigned value of a scalar variable (`opListPop`, `opListMutation`).

A print statement may interleave string literals and scalar expressions.
A scalar expression may stand alone. A function may pass a struct
parameter or its struct field on by reference. The parameter's name
cannot be a callee, a new variable or an assignment target.

A function may bind a reference, `ref r = y`, to a variable `y` that is
neither a list variable nor a struct parameter, read through it in any
operand, pass it to a `mut` parameter, and write through it, `r = e`,
with a scalar operand `e`. A reference is not declared otherwise, and no
pinned fragment has the form yet.

This grammar, `opExpr`, `opArg`, `opStmt` and the fragment
`OpFunctions`, is the one the soundness lemmas share, and it is not
pinned. A pinned fragment states its own definitions and is proved
included in it, so the grammar widens without changing a pinned
statement.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- Every recognized mutation has a known list receiver, a mutation
name, and ordinary scalar arguments that need no temporary borrow. -/
theorem opListPop_args {prog : Program} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opListPop prog L R P e = true) :
    ∃ x args, e = .method (.var x) "pop" args ∧ x ∈ L ∧ opArgs prog P args = true := by
  unfold opListPop at h
  split at h
  · rename_i x
    exact ⟨x, [], rfl, List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1, by simp [opArgs]⟩
  · rename_i x i
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨x, [i], rfl, h.1.1.1, by simp [opArgs, opArg_of_expr h.1.2]⟩
  · cases h

theorem opListMutation_args {prog : Program} {L R : List Name} {P : List (Name × Ty)} {e : Expr}
    (h : opListMutation prog L R P e = true) :
    ∃ x name args, e = .method (.var x) name args ∧ x ∈ L ∧
      (name = "append" ∨ name = "pop") ∧ opArgs prog P args = true := by
  unfold opListMutation at h
  split at h
  · rename_i x a
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨x, "append", [a], rfl, h.1.1.1, .inl rfl, by simp [opArgs, opArg_of_expr h.1.2]⟩
  · obtain ⟨x, args, eq, named, ops⟩ := opListPop_args h
    exact ⟨x, "pop", args, eq, named, .inr rfl, ops⟩

mutual
/-- A statement of the first version of the fragment of list locals whose
calls run no code of a struct is a statement of this fragment with no
struct parameters. -/
theorem opStmt_of_list (prog : Program) (L : List Name) : ∀ s : Stmt, listStmt prog L s = true →
    stmtFree prog s = true → opStmt prog L [] [] s = true
  | .pass, _, _ | .ret none, _, _ => by simp [opStmt]
  | .expr (.call f args), h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2]
  | .ret (some e), h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2]
  | .decl x t init, h, free => by
    simp only [listStmt] at h
    simp only [stmtFree] at free
    simp only [opStmt, List.lookup, Option.isNone_none, Bool.true_and, List.contains_nil, Bool.not_false]
    by_cases hx : L.contains x = true
    · simp only [hx, ite_true, Bool.and_eq_true] at h ⊢
      apply Bool.or_eq_true_iff.mpr
      left
      obtain ⟨u, es, rfl, rfl, elem, elems, frees⟩ := listInit_parts h.1
      simp only [opListInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨elem, trivial⟩, fun e mem => ⟨opExpr_of_scalar e (elems e mem) (frees e mem),
        opListUses_of_scalar e (elems e mem) (avoids_list (by simpa using h.2) e mem)⟩⟩
    · simp only [hx, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases init with
      | none => rfl
      | some e =>
        simp only [Option.all_some, Bool.and_eq_true] at h free ⊢
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr
          ⟨opExpr_of_scalar e h.2.1 free, opListUses_of_scalar e h.2.1 h.2.2⟩))
  | .assign (.var x) e, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp [opStmt, opExpr_of_scalar _ h.1 free, opListUses_of_scalar _ h.1 h.2, List.lookup]
  | .print args, h, free => by
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp only [stmtFree, List.all_eq_true] at free
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true]
    exact fun e mem => ⟨opPrintExpr_iff.mpr (.inl (opExpr_of_scalar e (h e mem).1 (free e mem))),
      opListUses_of_scalar e (h e mem).1 (h e mem).2⟩
  | .ifElse c yes no, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1.1 free.1.1, opListUses_of_scalar _ h.1.1.1 h.1.1.2,
      opBlock_of_list prog L yes h.1.2 free.1.2, opBlock_of_list prog L no h.2 free.2]
  | .whileLoop c body, h, free => by
    simp only [listStmt, Bool.and_eq_true] at h
    simp only [stmtFree, Bool.and_eq_true] at free
    simp [opStmt, opExpr_of_scalar c h.1.1 free.1, opListUses_of_scalar _ h.1.1 h.1.2,
      opBlock_of_list prog L body h.2 free.2]
  | .expr (.int _), h, _ | .expr (.bool _), h, _ | .expr (.str _), h, _ | .expr (.place _), h, _
  | .expr (.transfer _), h, _ | .expr (.copy _), h, _ | .expr (.method ..), h, _
  | .expr (.unary ..), h, _ | .expr (.binary ..), h, _ | .expr (.list ..), h, _
  | .expr (.listInit ..), h, _ | .expr (.withDrops ..), h, _ | .expr (.temp ..), h, _
  | .assign (.field ..) _, h, _ | .assign (.index ..) _, h, _ | .assign (.transferred _) _, h, _
  | .refDecl .., h, _ | .discard _, h, _ | .drop _, h, _ | .dropIfPresent _, h, _ => by
    simp [listStmt] at h

/-- A block of the first version of the fragment of list locals whose
calls run no code of a struct is a block of this fragment with no struct
parameters. -/
theorem opBlock_of_list (prog : Program) (L : List Name) : ∀ b : List Stmt, listBlock prog L b = true →
    blockFree prog b = true → opBlock prog L [] [] b = true
  | [], _, _ => by simp [opBlock]
  | s :: rest, h, free => by
    simp only [listBlock, Bool.and_eq_true] at h
    simp only [blockFree, Bool.and_eq_true] at free
    simp [opBlock, opStmt_of_list prog L s h.1 free.1, opBlock_of_list prog L rest h.2 free.2]
end

/-- A program of the first version of the fragment of list locals is a
program of this fragment. -/
theorem ListFunctions.v1.ops {prog : Program} (h : ListFunctions.v1 prog) : OpFunctions prog := by
  refine ⟨h.1, fun fd mem => ?_⟩
  obtain ⟨list, free⟩ := h.2 fd mem
  obtain ⟨params, out, origin, body⟩ := listFun_parts list
  have none := structParams_scalar (prog := prog) params
  have result : fd.result = .noneType ∨ fd.result = .int ∨ fd.result = .bool := by
    simp only [listFun, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at list
    rcases list.1.1.2 with (r | r) | r <;> simp [r]
  have ops := opBlock_of_list prog _ _ body free
  have refs := refNamesBlock_of_op prog _ _ _ ops
  simp only [opFun, none, refs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true']
  refine ⟨⟨⟨fun prm mem => ⟨⟨.inl (params prm mem), ?_⟩, by simp⟩, ?_⟩, origin⟩, ops⟩
  · simpa using out prm mem
  · rcases result with r | r | r <;> simp [r]

end MojoGrimoire.Soundness
