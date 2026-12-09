import MojoGrimoire.Soundness.StructElab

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

mutual
/-- A statement of the fragment assigns no proper part of a variable, so it
gathers no assigned part. -/
theorem scanStmt_parts_nil (prog : Program) (L : List Name) (P : List (Name × Ty)) {s : Stmt}
    (h : opStmt prog L P s = true) :
    ∀ (env : TyEnv) (refs : List Name) (held empty : List (Name × List Name)),
      (scanStmt prog env refs held empty s).parts = [] := by
  intro env refs held empty
  match s with
  | .pass | .ret _ | .decl _ _ _ | .print _ => rfl
  | .expr e => cases e <;> rfl
  | .assign p value =>
    cases p with
    | var name =>
      show (scanStmt prog env refs held empty (.assign (.var name) value)).parts = []
      simp [scanStmt, MojoGrimoire.Check.splitPlace]
    | field q f => simp [opStmt] at h
    | index q i => simp [opStmt] at h
    | transferred q => simp [opStmt] at h
  | .refDecl _ _ | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at h
  | .ifElse c a b =>
    have h' : opBlock prog L P a = true ∧ opBlock prog L P b = true := by
      simp only [opStmt, Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩
    simp [scanStmt, scanBlock_parts_nil prog L P h'.1, scanBlock_parts_nil prog L P h'.2]
  | .whileLoop c body =>
    have h' : opBlock prog L P body = true := by
      simp only [opStmt, Bool.and_eq_true] at h
      exact h.2
    simp [scanStmt, scanBlock_parts_nil prog L P h']

/-- A block of the fragment assigns no proper part of a variable, so it
gathers no assigned part. -/
theorem scanBlock_parts_nil (prog : Program) (L : List Name) (P : List (Name × Ty)) {b : List Stmt}
    (h : opBlock prog L P b = true) :
    ∀ (env : TyEnv) (refs : List Name) (held empty : List (Name × List Name)),
      (scanBlock prog env refs held empty b).parts = [] := by
  intro env refs held empty
  match b with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp (by simpa [opBlock] using h)
    simp [scanBlock, scanStmt_parts_nil prog L P hs env refs held empty,
      scanBlock_parts_nil prog L P hr]
end

/-- Naming temporary origins preserves a literal of scalar elements whose
calls run no code of a struct. -/
theorem tempExpr_listLiteral (prog : Program) (fragment : OpFunctions prog) (env : TyEnv) (acc : Temps)
    (t : Ty) (es : List Expr) (free : ∀ e ∈ es, callsFree prog e = true)
    (h : ∀ e ∈ es, scalarExpr e = true) :
    tempExpr prog env acc (.list t es) = (.list t es, acc) := by
  have ha : scalarArgs es = true := (scalarArgs_eq_all es).trans (List.all_eq_true.mpr h)
  have hf : callsFreeArgs prog es = true := (callsFreeArgs_eq_all prog es).trans (List.all_eq_true.mpr free)
  simp [tempExpr, tempArgs_field fragment.noOrigins env acc es (opArgs_of_scalar es ha hf)]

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
    elabOps_field ctx owned es _ [] (opArgs_of_scalar es ha hf), reduceCtorEq, beq_iff_eq, ite_false]

mutual
/-- The temporary pass preserves a statement of the fragment and
introduces no declarations. -/
theorem tempStmt_struct {L : List Name} {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (env : TyEnv) (k : Nat) (s : Stmt) (h : opStmt prog L P s = true) :
    tempStmt prog env k s = ([s], k) := by
  have noOrigins := fragment.noOrigins
  match s with
  | .pass | .decl _ _ none => rfl
  | .decl x t (some e) =>
    rcases (opStmt_decl h).2 with ⟨-, u, es, -, eq, -, elems, frees, -⟩ | ⟨-, -, expr⟩
    · cases eq
      simp [tempStmt, tempExpr_listLiteral prog fragment env (k, []) _ es frees elems, withTemps, tempDecls]
    · simp [tempStmt, tempExpr_field noOrigins env (k, []) e (opArg_of_expr (expr e rfl).1),
        withTemps, tempDecls]
  | .assign (.var x) e =>
    simp only [opStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempPlace, tempExpr_field noOrigins env (k, []) e (opArg_of_expr h.1.2),
      withTemps, tempDecls]
  | .print args =>
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true] at h
    have ha : opArgs prog P args = true := by
      rw [opArgs_eq_all, List.all_eq_true]
      exact fun e mem => opArg_of_expr (h e mem).1
    simp [tempStmt, tempArgs_field noOrigins env (k, []) args ha, withTemps, tempDecls]
  | .ifElse c yes no =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    simp [tempStmt, tempExpr_field noOrigins env (k, []) c (opArg_of_expr hc),
      tempBlock_struct prog fragment env k yes hy, tempBlock_struct prog fragment env k no hn, tempDecls]
  | .whileLoop c body =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    simp [tempStmt, tempExpr_field noOrigins env (k, []) c (opArg_of_expr hc),
      tempBlock_struct prog fragment env k body hb, tempDecls]
  | .expr e =>
    have ht : tempExpr prog env (k, []) e = (e, (k, [])) :=
      tempExpr_field noOrigins env (k, []) e (opArg_of_expr (opStmt_expr h).1)
    simp [tempStmt, ht, withTemps, tempDecls]
  | .ret none => rfl
  | .ret (some e) =>
    simp only [opStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempExpr_field noOrigins env (k, []) e (opArg_of_expr h.1), withTemps, tempDecls]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at h
termination_by structural s

/-- Every block of the fragment passes through temporary naming unchanged. -/
theorem tempBlock_struct {L : List Name} {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (env : TyEnv) (k : Nat) (body : List Stmt) (h : opBlock prog L P body = true) :
    tempBlock prog env k body = (body, k) := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [tempBlock, tempStmt_struct prog fragment env k s hs, tempBlock_struct prog fragment _ k rest hr]
termination_by structural body
end

mutual
/-- In a program of the fragment, elaboration preserves a statement of
the fragment in a context with no owned slots. -/
theorem elabStmt_struct {L : List Name} {P : List (Name × Ty)} (ctx : Ctx) (fragment : OpFunctions ctx.prog)
    (owned : ctx.owned = []) (s : Stmt) (after : List Place)
    (h : opStmt ctx.prog L P s = true) : elabStmt ctx s after = [s] := by
  match s with
  | .pass | .decl _ _ none => simp [elabStmt, owned, drops, dropsAfter]
  | .decl x t (some e) =>
    rcases (opStmt_decl h).2 with ⟨-, u, es, -, eq, -, elems, frees, -⟩ | ⟨-, -, expr⟩
    · cases eq
      simp [elabStmt, elabExpr_listLiteral ctx owned true u es _ frees elems, owned, drops, dropsAfter,
        keptSlots]
    · simp [elabStmt, elabExpr_field ctx owned true e _ (opArg_of_expr (expr e rfl).1), owned, drops,
      dropsAfter, keptSlots]
  | .assign (.var x) e =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact assign_field ctx fragment owned x e after h.1.2
  | .print args =>
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp [elabStmt, elabPrintArgs, printOps_field ctx owned args _ args fun e mem => (h e mem).1,
      owned, drops, dropsAfter]
  | .ifElse c yes no =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    simp [elabStmt, owned, drops, elabExpr_field ctx owned true c _ (opArg_of_expr hc),
      elabBlock_struct ctx fragment owned yes after hy, elabBlock_struct ctx fragment owned no after hn]
  | .whileLoop c body =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    simp [elabStmt, owned, drops, elabExpr_field ctx owned false c _ (opArg_of_expr hc),
      elabBlock_struct ctx fragment owned body _ hb]
  | .expr e =>
    simp [elabStmt, owned, drops, dropsAfter,
      elabExpr_field ctx owned true e _ (opArg_of_expr (opStmt_expr h).1)]
  | .ret none => simp [elabStmt]
  | .ret (some e) =>
    simp only [opStmt, Bool.and_eq_true] at h
    simp [elabStmt, elabReturn_field ctx owned e h.1]
  | .assign (.field ..) _ | .assign (.index ..) _ | .assign (.transferred _) _
  | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at h
termination_by structural s

/-- In a program of the fragment, elaboration keeps the syntax of every
statement of a block of the fragment with no owned slots, even as the
declarations change the environment of the suffix. -/
theorem elabBlock_struct {L : List Name} {P : List (Name × Ty)} (ctx : Ctx) (fragment : OpFunctions ctx.prog)
    (owned : ctx.owned = []) (body : List Stmt) (after : List Place)
    (h : opBlock ctx.prog L P body = true) : (elabBlockLive ctx body after).2 = body := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp only [elabBlockLive]
    let next : Ctx := { ctx with
      sl := (scopeAfter ctx.prog ctx.sl ctx.env s).1
      env := (scopeAfter ctx.prog ctx.sl ctx.env s).2 }
    cases hb : bareDecl s with
    | true =>
      simp only [ite_true, List.singleton_append]
      rw [elabBlock_struct next fragment owned rest after hr]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      let must := mustWriteBlock (scopeAfter ctx.prog ctx.sl ctx.env s).1 rest ctx.mustWrite
      let ctx' : Ctx := { ctx with mustWrite := must }
      rw [elabStmt_struct ctx' fragment owned s _ hs]
      simp only [List.singleton_append]
      rw [elabBlock_struct next fragment owned rest after hr]
termination_by structural body
end

/-- Scalar parameters and `read` struct parameters own no slot that a drop
destroys: a struct parameter is not `var`. -/
theorem ownedParams_struct {prog : Program} {params : List Param}
    (each : ∀ prm ∈ params, scalarParam prm = true ∨ structParam prog prm = true) :
    ownedParams params = [] := by
  simp only [ownedParams, paramSlots, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  rcases each prm mem with h | h
  · rcases (scalarParam_parts h).2 with t | t <;> simp [t, needsDrop]
  · simp only [structParam, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1]

/-- In a program of the fragment, a function with scalar and struct
parameters and a body of the fragment, with no destructor-owned slots,
elaborates to itself, whatever its name, result and origin. Locals parsed
from source satisfy the slot condition; names beginning with a percent
sign are reserved for the elaborator's hidden temporaries. -/
theorem elabFun_struct {L : List Name} {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (fd : FunDecl) (params : ∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true)
    (h : opBlock prog L P fd.body = true) (slots : declaredBlock fd.body = []) :
    elabFun prog fd = fd := by
  have owned := ownedParams_struct params
  obtain ⟨name, ps, result, body, origin⟩ := fd
  have noOut : ∀ prm ∈ ps, prm.conv ≠ .out := by
    intro prm mem
    rcases params prm mem with h | h
    · obtain ⟨conv, -⟩ := scalarParam_parts h
      intro hout; rw [hout] at conv
      rcases conv with c | c | c <;> cases c
    · simp only [structParam, Bool.and_eq_true] at h
      intro hout; rw [hout] at h
      cases h.1
  have resNone : (⟨name, ps, result, body, origin⟩ : FunDecl).resultOut = none := by
    rw [FunDecl.resultOut, List.find?_eq_none]
    intro p mem
    simp [noOut p mem]
  have partsNil : assignedParts prog (paramEnv ps) ps body = [] := by
    simp [assignedParts, orderedParts,
      scanBlock_parts_nil prog L P h (paramEnv ps) [] (startHeld ps) []]
  simp only at params h slots owned partsNil
  simp [elabFun, outResult, resNone, tempBlock_struct prog fragment _ 0 body h, elabBody, owned, slots,
    partsNil, paramParts, MojoGrimoire.Check.union, drops, MojoGrimoire.Elab.Slots.partsUnder]
  exact elabBlock_struct _ fragment rfl body _ h

/-- A program of the fragment with no destructor-owned locals is itself
the result of elaboration: its functions elaborate to themselves, and the
fragment leaves its structs as they are. The program's declaration order
is preserved for every representation of that order. -/
theorem elabProgram_struct (prog : Program) (h : OpFunctions prog)
    (slots : ∀ fd ∈ prog.funs, declaredBlock fd.body = []) : elabProgram prog = prog := by
  obtain ⟨structs, funs⟩ := id h
  have same : prog.funs.map (elabFun prog) = prog.funs := by
    conv => rhs; rw [← List.map_id prog.funs]
    apply List.map_congr_left
    intro fd mem
    obtain ⟨params, -, -, -, body⟩ := opFun_parts (funs fd mem)
    exact elabFun_struct prog h fd params body (slots fd mem)
  have sameStructs : prog.structs.map (elabStruct prog) = prog.structs := by
    conv => rhs; rw [← List.map_id prog.structs]
    exact List.map_congr_left fun sd mem => (structs sd mem).2
  cases prog with
  | mk ss fs order =>
    simp only at same sameStructs
    simp [elabProgram, same, sameStructs]

end MojoGrimoire.Soundness
