import MojoGrimoire.Soundness.ScalarElab

/-!
Elaboration preserves every function of the fragment whose locals have
source names and whose calls run no code of a struct, and so every source
program of them, whose structs the fragment leaves as they are. A list of
`Int`s or `Bool`s needs no destruction (`needsDrop`), so a list
declaration, like a scalar one, owns no slot
that a drop destroys, and its literal of scalar elements, which makes no
call with a temporary origin and keeps its elements, elaborates to
itself. The statements of the scalar fragment elaborate to themselves as
`MojoGrimoire.Soundness.ScalarElab` shows of their expressions, and both
passes preserve branches and loop bodies. A hidden temporary, recognizable
by its reserved name, can own a slot even at scalar type, so the theorems
about functions and programs state the slot condition explicitly.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporary origins preserves a literal of scalar elements whose
calls run no code of a struct. -/
theorem tempExpr_listLiteral (prog : Program) (fragment : ListFunctions prog) (env : TyEnv) (acc : Temps)
    (t : Ty) (es : List Expr) (free : ∀ e ∈ es, callsFree prog e = true)
    (h : ∀ e ∈ es, scalarExpr e = true) :
    tempExpr prog env acc (.list t es) = (.list t es, acc) := by
  have ha : scalarArgs es = true := (scalarArgs_eq_all es).trans (List.all_eq_true.mpr h)
  have hf : callsFreeArgs prog es = true := (callsFreeArgs_eq_all prog es).trans (List.all_eq_true.mpr free)
  simp [tempExpr, tempArgs_scalar prog fragment env acc es hf ha]

/-- With no owned slots to destroy, elaborating a literal of a list type,
of scalar elements whose calls run no code of a struct, keeps its
syntax. -/
theorem elabExpr_listLiteral (ctx : Ctx) (owned : ctx.owned = [])
    (top : Bool) (u : Ty) (es : List Expr) (after : List Place)
    (free : ∀ e ∈ es, callsFree ctx.prog e = true) (h : ∀ e ∈ es, scalarExpr e = true) :
    (elabExpr ctx top (.list (.list u) es) after).out = .list (.list u) es := by
  have ha : scalarArgs es = true := (scalarArgs_eq_all es).trans (List.all_eq_true.mpr h)
  have hf : callsFreeArgs ctx.prog es = true :=
    (callsFreeArgs_eq_all ctx.prog es).trans (List.all_eq_true.mpr free)
  simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops,
    elabOps_scalar ctx owned es _ [] hf ha, reduceCtorEq, beq_iff_eq, ite_false]

mutual
/-- The temporary pass preserves a statement of the fragment whose calls
run no code of a struct, and introduces no declarations. -/
theorem tempStmt_list {L : List Name} (prog : Program) (fragment : ListFunctions prog) (env : TyEnv)
    (k : Nat) (s : Stmt) (free : stmtFree prog s = true) (h : listStmt prog L s = true) :
    tempStmt prog env k s = ([s], k) := by
  match s with
  | .pass | .decl _ _ none => rfl
  | .decl x t (some e) =>
    rcases listStmt_decl h with ⟨-, u, es, -, eq, -, elems, frees, -⟩ | ⟨-, -, expr⟩
    · cases eq
      simp [tempStmt, tempExpr_listLiteral prog fragment env (k, []) _ es frees elems, withTemps, tempDecls]
    · have fe : callsFree prog e = true := by simpa [stmtFree] using free
      simp [tempStmt, tempExpr_scalar prog fragment env (k, []) e fe (expr e rfl).1, withTemps, tempDecls]
  | .assign (.var x) e =>
    simp only [listStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempPlace, tempExpr_scalar prog fragment env (k, []) e free h.1, withTemps, tempDecls]
  | .print args =>
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    have ha : scalarArgs args = true :=
      (scalarArgs_eq_all args).trans (List.all_eq_true.mpr fun e mem => (h e mem).1)
    simp [tempStmt, tempArgs_scalar prog fragment env (k, []) args
      ((callsFreeArgs_eq_all prog args).trans free) ha, withTemps, tempDecls]
  | .ifElse c yes no =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    obtain ⟨fcy, fn⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    obtain ⟨fc, fy⟩ := Bool.and_eq_true_iff.mp fcy
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) c fc hc,
      tempBlock_list prog fragment env k yes fy hy,
      tempBlock_list prog fragment env k no fn hn, tempDecls]
  | .whileLoop c body =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    obtain ⟨fc, fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) c fc hc,
      tempBlock_list prog fragment env k body fb hb, tempDecls]
  | .expr e =>
    obtain ⟨f, args, rfl, ha, -⟩ := listStmt_expr h
    have ht : tempExpr prog env (k, []) (.call f args) = (.call f args, (k, [])) :=
      tempExpr_scalar prog fragment env (k, []) (.call f args) free ha
    simp [tempStmt, ht, withTemps, tempDecls]
  | .ret none => rfl
  | .ret (some e) =>
    simp only [listStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) e free h.1, withTemps, tempDecls]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => simp [listStmt] at h
termination_by structural s

/-- Every block of the fragment whose calls run no code of a struct passes
through temporary naming unchanged. -/
theorem tempBlock_list {L : List Name} (prog : Program) (fragment : ListFunctions prog) (env : TyEnv)
    (k : Nat) (body : List Stmt) (free : blockFree prog body = true) (h : listBlock prog L body = true) :
    tempBlock prog env k body = (body, k) := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fs, fr⟩ := Bool.and_eq_true_iff.mp (by simpa only [blockFree] using free)
    simp [tempBlock, tempStmt_list prog fragment env k s fs hs, tempBlock_list prog fragment _ k rest fr hr]
termination_by structural body
end

mutual
/-- In a program of the fragment, elaboration preserves a statement of
the fragment whose calls run no code of a struct, in a context with no
owned slots. -/
theorem elabStmt_list {L : List Name} (ctx : Ctx) (fragment : ListFunctions ctx.prog)
    (owned : ctx.owned = []) (s : Stmt) (after : List Place) (free : stmtFree ctx.prog s = true)
    (h : listStmt ctx.prog L s = true) : elabStmt ctx s after = [s] := by
  match s with
  | .pass | .decl _ _ none => simp [elabStmt, owned, drops]
  | .decl x t (some e) =>
    rcases listStmt_decl h with ⟨-, u, es, -, eq, -, elems, frees, -⟩ | ⟨-, -, expr⟩
    · cases eq
      simp [elabStmt, elabExpr_listLiteral ctx owned true u es _ frees elems, owned, drops]
    · have fe : callsFree ctx.prog e = true := by simpa [stmtFree] using free
      simp [elabStmt, elabExpr_scalar ctx owned true e _ fe (expr e rfl).1, owned, drops]
  | .assign (.var x) e =>
    simp only [listStmt, Bool.and_eq_true] at h
    exact assign_scalar ctx fragment owned x e after free h.1
  | .print args =>
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp [elabStmt, elabPrintArgs, printOps_scalar ctx owned args _ args free
      (List.all_eq_true.mpr fun e mem => (h e mem).1), owned, drops]
  | .ifElse c yes no =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    obtain ⟨fcy, fn⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    obtain ⟨fc, fy⟩ := Bool.and_eq_true_iff.mp fcy
    simp [elabStmt, owned, drops, elabExpr_scalar ctx owned true c _ fc hc,
      elabBlock_list ctx fragment owned yes after fy hy, elabBlock_list ctx fragment owned no after fn hn]
  | .whileLoop c body =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    obtain ⟨fc, fb⟩ := Bool.and_eq_true_iff.mp (by simpa only [stmtFree] using free)
    simp [elabStmt, owned, drops, elabExpr_scalar ctx owned false c _ fc hc,
      elabBlock_list ctx fragment owned body _ fb hb]
  | .expr e =>
    obtain ⟨f, args, rfl, ha, -⟩ := listStmt_expr h
    simp [elabStmt, owned, drops, elabExpr_scalar ctx owned true (.call f args) _ free ha]
  | .ret none => simp [elabStmt]
  | .ret (some e) =>
    simp only [listStmt, Bool.and_eq_true] at h
    simp [elabStmt, elabReturn_scalar ctx owned e free h.1]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => simp [listStmt] at h
termination_by structural s

/-- In a program of the fragment, elaboration keeps the syntax of every
statement of the fragment whose calls run no code of a struct, in a block
with no owned slots, even as the declarations change the environment of
the suffix. -/
theorem elabBlock_list {L : List Name} (ctx : Ctx) (fragment : ListFunctions ctx.prog)
    (owned : ctx.owned = []) (body : List Stmt) (after : List Place) (free : blockFree ctx.prog body = true)
    (h : listBlock ctx.prog L body = true) : (elabBlockLive ctx body after).2 = body := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fs, fr⟩ := Bool.and_eq_true_iff.mp (by simpa only [blockFree] using free)
    simp [elabBlockLive, elabStmt_list ctx fragment owned s _ fs hs]
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    exact elabBlock_list { ctx with sl, env } fragment owned rest after fr hr
termination_by structural body
end

/-- Scalar parameters own no slot that a drop destroys. -/
theorem ownedParams_scalar {params : List Param} (scalar : ∀ prm ∈ params, scalarParam prm = true) :
    ownedParams params = [] := by
  simp only [ownedParams, paramSlots, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  rcases (scalarParam_parts (scalar prm mem)).2 with t | t <;> simp [t, needsDrop]

/-- In a program of the fragment, a function with scalar parameters and a
body of the fragment whose calls run no code of a struct, with no
destructor-owned slots, elaborates to itself, whatever its name, result and
origin. Locals parsed from source satisfy the slot condition; names
beginning with a percent sign are reserved for the elaborator's hidden
temporaries. -/
theorem elabFun_list {L : List Name} (prog : Program) (fragment : ListFunctions prog) (fd : FunDecl)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true) (free : blockFree prog fd.body = true)
    (h : listBlock prog L fd.body = true) (slots : declaredBlock fd.body = []) :
    elabFun prog fd = fd := by
  have owned := ownedParams_scalar params
  obtain ⟨name, ps, result, body, origin⟩ := fd
  simp only at params h slots owned free
  simp [elabFun, tempBlock_list prog fragment _ 0 body free h, elabBody, owned, slots,
    MojoGrimoire.Check.union, drops]
  exact elabBlock_list _ fragment rfl body _ free h

/-- A program of the fragment with no destructor-owned locals is itself
the result of elaboration: its functions elaborate to themselves, and the
fragment leaves its structs as they are. The program's declaration order
is preserved for every representation of that order. -/
theorem elabProgram_list (prog : Program) (h : ListFunctions prog)
    (slots : ∀ fd ∈ prog.funs, declaredBlock fd.body = []) : elabProgram prog = prog := by
  obtain ⟨structs, funs⟩ := id h
  have same : prog.funs.map (elabFun prog) = prog.funs := by
    conv => rhs; rw [← List.map_id prog.funs]
    apply List.map_congr_left
    intro fd mem
    obtain ⟨params, -, -, body⟩ := listFun_parts (funs fd mem).1
    exact elabFun_list prog h fd params (funs fd mem).2 body (slots fd mem)
  have sameStructs : prog.structs.map (elabStruct prog) = prog.structs := by
    conv => rhs; rw [← List.map_id prog.structs]
    exact List.map_congr_left fun sd mem => (structs sd mem).2
  cases prog with
  | mk ss fs order =>
    simp only at same sameStructs
    simp [elabProgram, same, sameStructs]

end MojoGrimoire.Soundness
