import MojoGrimoire.Soundness.ScalarElab

/-!
Elaboration preserves every function of the fragment, and so every
program of them. A list of `Int`s or `Bool`s needs no destruction
(`needsDrop`), so a list declaration, like a scalar one, owns no slot
that a drop destroys, and its literal of scalar elements, which makes no
call with a temporary origin and keeps its elements, elaborates to
itself. The statements of the scalar fragment elaborate to themselves as
`MojoGrimoire.Soundness.ScalarElab` shows of their expressions, and both
passes preserve branches and loop bodies.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Naming temporary origins preserves a literal of scalar elements. -/
theorem tempExpr_listLiteral (prog : Program) (fragment : ListFunctions prog) (env : TyEnv) (acc : Temps)
    (t : Ty) (es : List Expr) (h : ∀ e ∈ es, scalarExpr e = true) :
    tempExpr prog env acc (.list t es) = (.list t es, acc) := by
  have ha : scalarArgs es = true := (scalarArgs_eq_all es).trans (List.all_eq_true.mpr h)
  simp [tempExpr, tempArgs_scalar prog fragment env acc es ha]

/-- With no owned slots to destroy, elaborating a literal of scalar
elements of a list type keeps its syntax. -/
theorem elabExpr_listLiteral (ctx : Ctx) (noStructs : ctx.prog.structs = []) (owned : ctx.owned = [])
    (top : Bool) (u : Ty) (es : List Expr) (after : List Place) (h : ∀ e ∈ es, scalarExpr e = true) :
    (elabExpr ctx top (.list (.list u) es) after).out = .list (.list u) es := by
  have ha : scalarArgs es = true := (scalarArgs_eq_all es).trans (List.all_eq_true.mpr h)
  simp only [elabExpr, owned, (opDrops_no_owned ..).1, (opDrops_no_owned ..).2, out_no_drops,
    elabOps_scalar ctx noStructs owned es _ [] ha, reduceCtorEq, beq_iff_eq, ite_false]

/-- A declaration of the fragment is a list declaration, of a list
variable, or a scalar declaration whose initializer, if any, is a scalar
expression. -/
theorem listStmt_decl {L : List Name} {x : Name} {t : Ty} {init : Option Expr}
    (h : listStmt L (.decl x t init) = true) :
    (x ∈ L ∧ ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, scalarExpr e = true) ∧ ∀ e ∈ es, avoids L e = true) ∨
    (x ∉ L ∧ (t = .int ∨ t = .bool) ∧ ∀ e, init = some e → scalarExpr e = true ∧ avoids L e = true) := by
  simp only [listStmt] at h
  split at h
  · rename_i named
    obtain ⟨shape, avoid⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨u, es, rfl, rfl, elem, elems⟩ := listInit_parts shape
    exact .inl ⟨by simpa using named, u, es, rfl, rfl, elem, elems, avoids_list (by simpa using avoid)⟩
  · rename_i out
    obtain ⟨ty, expr⟩ := Bool.and_eq_true_iff.mp h
    refine .inr ⟨by simpa using out, by simpa only [beq_iff_eq] using Bool.or_eq_true_iff.mp ty, ?_⟩
    rintro e rfl
    simpa using expr

mutual
/-- The temporary pass preserves a statement of the fragment and
introduces no declarations. -/
theorem tempStmt_list {L : List Name} (prog : Program) (fragment : ListFunctions prog) (env : TyEnv)
    (k : Nat) (s : Stmt) (h : listStmt L s = true) : tempStmt prog env k s = ([s], k) := by
  match s with
  | .pass | .decl _ _ none => rfl
  | .decl x t (some e) =>
    rcases listStmt_decl h with ⟨-, u, es, -, eq, -, elems, -⟩ | ⟨-, -, expr⟩
    · cases eq
      simp [tempStmt, tempExpr_listLiteral prog fragment env (k, []) _ es elems, withTemps, tempDecls]
    · simp [tempStmt, tempExpr_scalar prog fragment env (k, []) e (expr e rfl).1, withTemps, tempDecls]
  | .assign (.var x) e =>
    simp only [listStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempPlace, tempExpr_scalar prog fragment env (k, []) e h.1.2, withTemps, tempDecls]
  | .print args =>
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    have ha : scalarArgs args = true :=
      (scalarArgs_eq_all args).trans (List.all_eq_true.mpr fun e mem => (h e mem).1)
    simp [tempStmt, tempArgs_scalar prog fragment env (k, []) args ha, withTemps, tempDecls]
  | .ifElse c yes no =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) c hc,
      tempBlock_list prog fragment env k yes hy,
      tempBlock_list prog fragment env k no hn, tempDecls]
  | .whileLoop c body =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) c hc,
      tempBlock_list prog fragment env k body hb, tempDecls]
  | .expr e =>
    obtain ⟨f, args, rfl, ha, -⟩ := listStmt_expr h
    have ht : tempExpr prog env (k, []) (.call f args) = (.call f args, (k, [])) :=
      tempExpr_scalar prog fragment env (k, []) (.call f args) ha
    simp [tempStmt, ht, withTemps, tempDecls]
  | .ret none => rfl
  | .ret (some e) =>
    simp only [listStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempExpr_scalar prog fragment env (k, []) e h.1, withTemps, tempDecls]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => simp [listStmt] at h
termination_by structural s

/-- Every block of the fragment passes through temporary naming unchanged. -/
theorem tempBlock_list {L : List Name} (prog : Program) (fragment : ListFunctions prog) (env : TyEnv)
    (k : Nat) (body : List Stmt) (h : listBlock L body = true) : tempBlock prog env k body = (body, k) := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [tempBlock, tempStmt_list prog fragment env k s hs, tempBlock_list prog fragment _ k rest hr]
termination_by structural body
end

mutual
/-- In a program of the fragment, elaboration preserves a statement of
the fragment in a context with no owned slots. -/
theorem elabStmt_list {L : List Name} (ctx : Ctx) (fragment : ListFunctions ctx.prog)
    (owned : ctx.owned = []) (s : Stmt) (after : List Place) (h : listStmt L s = true) :
    elabStmt ctx s after = [s] := by
  match s with
  | .pass | .decl _ _ none => simp [elabStmt, owned, drops]
  | .decl x t (some e) =>
    rcases listStmt_decl h with ⟨-, u, es, -, eq, -, elems, -⟩ | ⟨-, -, expr⟩
    · cases eq
      simp [elabStmt, elabExpr_listLiteral ctx fragment.1 owned true u es _ elems, owned, drops]
    · simp [elabStmt, elabExpr_scalar ctx fragment.1 owned true e _ (expr e rfl).1, owned, drops]
  | .assign (.var x) e =>
    simp only [listStmt, Bool.and_eq_true] at h
    exact assign_scalar ctx fragment owned x e after h.1.2
  | .print args =>
    simp only [listStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp [elabStmt, elabPrintArgs, printOps_scalar ctx fragment.1 owned args _ args
      (List.all_eq_true.mpr fun e mem => (h e mem).1), owned, drops]
  | .ifElse c yes no =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    simp [elabStmt, owned, drops, elabExpr_scalar ctx fragment.1 owned true c _ hc,
      elabBlock_list ctx fragment owned yes after hy, elabBlock_list ctx fragment owned no after hn]
  | .whileLoop c body =>
    simp only [listStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    simp [elabStmt, owned, drops, elabExpr_scalar ctx fragment.1 owned false c _ hc,
      elabBlock_list ctx fragment owned body _ hb]
  | .expr e =>
    obtain ⟨f, args, rfl, ha, -⟩ := listStmt_expr h
    simp [elabStmt, owned, drops, elabExpr_scalar ctx fragment.1 owned true (.call f args) _ ha]
  | .ret none => simp [elabStmt]
  | .ret (some e) =>
    simp only [listStmt, Bool.and_eq_true] at h
    simp [elabStmt, elabReturn_scalar ctx fragment.1 owned e h.1]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => simp [listStmt] at h
termination_by structural s

/-- In a program of the fragment, elaboration keeps the syntax of every
statement of the fragment in a block with no owned slots, even as the
declarations change the environment of the suffix. -/
theorem elabBlock_list {L : List Name} (ctx : Ctx) (fragment : ListFunctions ctx.prog)
    (owned : ctx.owned = []) (body : List Stmt) (after : List Place) (h : listBlock L body = true) :
    (elabBlockLive ctx body after).2 = body := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [elabBlockLive, elabStmt_list ctx fragment owned s _ hs]
    let (sl, env) := scopeAfter ctx.prog ctx.sl ctx.env s
    exact elabBlock_list { ctx with sl, env } fragment owned rest after hr
termination_by structural body
end

/-- Scalar parameters own no slot that a drop destroys. -/
theorem ownedParams_scalar {params : List Param} (scalar : ∀ prm ∈ params, scalarParam prm = true) :
    ownedParams params = [] := by
  simp only [ownedParams, paramSlots, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  rcases (scalarParam_parts (scalar prm mem)).2 with t | t <;> simp [t, needsDrop]

/-- In a program of the fragment, a function with scalar parameters and a
body of the fragment with no destructor-owned slots elaborates to itself,
whatever its name, result and origin. Locals parsed from source satisfy
the slot condition; names beginning with a percent sign are reserved for
the elaborator's hidden temporaries. -/
theorem elabFun_list {L : List Name} (prog : Program) (fragment : ListFunctions prog) (fd : FunDecl)
    (params : ∀ prm ∈ fd.params, scalarParam prm = true) (h : listBlock L fd.body = true)
    (slots : declaredBlock fd.body = []) :
    elabFun prog fd = fd := by
  have owned := ownedParams_scalar params
  obtain ⟨name, ps, result, body, origin⟩ := fd
  simp only at params h slots owned
  simp [elabFun, tempBlock_list prog fragment _ 0 body h, elabBody, owned, slots,
    MojoGrimoire.Check.union, drops]
  exact elabBlock_list _ fragment rfl body _ h

/-- A program of the fragment with no destructor-owned locals is itself
the result of elaboration. The program's declaration order is preserved
for every representation of that order. -/
theorem elabProgram_list (prog : Program) (h : ListFunctions prog)
    (slots : ∀ fd ∈ prog.funs, declaredBlock fd.body = []) : elabProgram prog = prog := by
  obtain ⟨hs, funs, -⟩ := id h
  have same : prog.funs.map (elabFun prog) = prog.funs := by
    conv => rhs; rw [← List.map_id prog.funs]
    apply List.map_congr_left
    intro fd mem
    obtain ⟨params, -, -, body⟩ := listFun_parts (funs fd mem)
    exact elabFun_list prog h fd params body (slots fd mem)
  cases prog with
  | mk ss fs order =>
    simp only at hs same
    subst ss
    simp [elabProgram, same]

end MojoGrimoire.Soundness
