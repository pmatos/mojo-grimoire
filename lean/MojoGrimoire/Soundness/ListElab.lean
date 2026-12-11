import MojoGrimoire.Soundness.ListValueElab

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
theorem scanStmt_parts_nil (prog : Program) (L R : List Name) (P : List (Name × Ty)) {s : Stmt}
    (h : opStmt prog L R P s = true) :
    ∀ (env : TyEnv) (refs : List Name) (held empty : List (Name × List Name)),
      (scanStmt prog env refs held empty s).parts = [] := by
  intro env refs held empty
  match s with
  | .pass | .ret _ | .decl _ _ _ | .print _ | .refDecl _ _ => rfl
  | .expr e => cases e <;> rfl
  | .assign p value =>
    cases p with
    | var name =>
      show (scanStmt prog env refs held empty (.assign (.var name) value)).parts = []
      simp [scanStmt, MojoGrimoire.Check.splitPlace]
    | index q i =>
      cases q with
      | var name =>
        show (scanStmt prog env refs held empty (.assign (.index (.var name) i) value)).parts = []
        simp [scanStmt, MojoGrimoire.Check.splitPlace]
      | field _ _ => simp [opStmt] at h
      | index _ _ => simp [opStmt] at h
      | transferred _ => simp [opStmt] at h
    | field q f => simp [opStmt] at h
    | transferred q => simp [opStmt] at h
  | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at h
  | .ifElse c a b =>
    have h' : opBlock prog L R P a = true ∧ opBlock prog L R P b = true := by
      simp only [opStmt, Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩
    simp [scanStmt, scanBlock_parts_nil prog L R P h'.1, scanBlock_parts_nil prog L R P h'.2]
  | .whileLoop c body =>
    have h' : opBlock prog L R P body = true := by
      simp only [opStmt, Bool.and_eq_true] at h
      exact h.2
    simp [scanStmt, scanBlock_parts_nil prog L R P h']

/-- A block of the fragment assigns no proper part of a variable, so it
gathers no assigned part. -/
theorem scanBlock_parts_nil (prog : Program) (L R : List Name) (P : List (Name × Ty)) {b : List Stmt}
    (h : opBlock prog L R P b = true) :
    ∀ (env : TyEnv) (refs : List Name) (held empty : List (Name × List Name)),
      (scanBlock prog env refs held empty b).parts = [] := by
  intro env refs held empty
  match b with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp (by simpa [opBlock] using h)
    simp [scanBlock, scanStmt_parts_nil prog L R P hs env refs held empty,
      scanBlock_parts_nil prog L R P hr]
end

/-- The declarations allowed by this statement grammar still allocate
only lists of scalar elements under their list-local names. -/
theorem ListLocalTypes.afterStmt {L R : List Name} {P : List (Name × Ty)} {env : TyEnv}
    (locals : ListLocalTypes L env) (prog : Program) (slots : Slots) (s : Stmt)
    (shape : opStmt prog L R P s = true) : ListLocalTypes L (Elab.scopeAfter prog slots env s).2 := by
  apply locals.scopeAfter
  · rintro x e rfl
    obtain ⟨-, -, -, out, -⟩ := opStmt_refDecl shape
    exact out
  · rintro x t init rfl named
    rcases (opStmt_decl shape).2 with ⟨-, literal | blank⟩ | ⟨out, -⟩
    · obtain ⟨u, _, rfl, -, ty, -, -⟩ := opListInit_parts literal
      exact ⟨u, rfl, ty⟩
    · obtain ⟨u, rfl, -, ty⟩ := opBlankListDecl_parts blank
      exact ⟨u, rfl, ty⟩
    · exact (out named).elim

mutual
/-- The temporary pass preserves a statement of the fragment and
introduces no declarations. -/
theorem tempStmt_struct {L R : List Name} {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (env : TyEnv) (locals : ListLocalTypes L env) (k : Nat) (s : Stmt) (h : opStmt prog L R P s = true) :
    tempStmt prog env k s = ([s], k) := by
  have noOrigins := fragment.noOrigins
  match s with
  | .pass | .decl _ _ none => rfl
  | .decl x t (some e) =>
    rcases (opStmt_decl h).2 with ⟨-, literal | blank⟩ | ⟨-, -, expr⟩
    · obtain ⟨u, es, rfl, eq, -, -, elems⟩ := opListInit_parts literal
      cases eq
      simp [tempStmt, tempExpr_listLiteral prog fragment env (k, []) _ es elems, withTemps, tempDecls]
    · obtain ⟨_, -, eq, -⟩ := opBlankListDecl_parts blank
      cases eq
    · rcases expr e rfl with plain | pop
      · simp [tempStmt, tempExpr_field noOrigins env (k, []) e (opArg_of_expr plain.1), withTemps, tempDecls]
      · obtain ⟨r, args, rfl, named, ops⟩ := opListPop_args pop
        simp [tempStmt, tempExpr_listMethod noOrigins locals named (.inr rfl) ops (k, []), withTemps, tempDecls]
  | .assign (.var x) e =>
    simp only [opStmt, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with plain | ⟨-, special⟩
    · simp [tempStmt, tempPlace, tempExpr_field noOrigins env (k, []) e (opArg_of_expr plain.1),
        withTemps, tempDecls]
    · split at special
      · obtain ⟨u, es, rfl, -, -, elems⟩ := opListLiteralValue_parts special
        simp [tempStmt, tempPlace, tempExpr_listLiteral prog fragment env (k, []) _ es elems, withTemps, tempDecls]
      · obtain ⟨r, args, rfl, named, ops⟩ := opListPop_args special
        simp [tempStmt, tempPlace, tempExpr_listMethod noOrigins locals named (.inr rfl) ops (k, []),
          withTemps, tempDecls]
  | .assign (.index (.var x) i) e =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact tempStmt_listElementAssign prog fragment env k x i e h.1.1.1.2 h.1.2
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
      tempBlock_struct prog fragment env locals k yes hy, tempBlock_struct prog fragment env locals k no hn, tempDecls]
  | .whileLoop c body =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    simp [tempStmt, tempExpr_field noOrigins env (k, []) c (opArg_of_expr hc),
      tempBlock_struct prog fragment env locals k body hb, tempDecls]
  | .expr e =>
    rcases opStmt_expr h with plain | mutation
    · have ht := tempExpr_field noOrigins env (k, []) e (opArg_of_expr plain.1)
      simp [tempStmt, ht, withTemps, tempDecls]
    · obtain ⟨x, name, args, rfl, named, method, ops⟩ := opListMutation_args mutation
      simp [tempStmt, tempExpr_listMethod noOrigins locals named method ops (k, []), withTemps, tempDecls]
  | .ret none => rfl
  | .ret (some e) =>
    simp only [opStmt, Bool.and_eq_true] at h
    simp [tempStmt, tempExpr_field noOrigins env (k, []) e (opArg_of_expr h.1), withTemps, tempDecls]
  | .refDecl x e =>
    obtain ⟨y, rfl, -, -, -, -, notP⟩ := opStmt_refDecl h
    have arg : opArg prog P (.place (.var y)) = true := by simp [opArg, opExpr, notP]
    simp [tempStmt, tempExpr_field noOrigins env (k, []) _ arg, withTemps, tempDecls]
  | .assign (.field ..) _ | .assign (.transferred _) _
  | .assign (.index (.field ..) _) _ | .assign (.index (.index ..) _) _
  | .assign (.index (.transferred _) _) _
  | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at h
termination_by structural s

/-- Every block of the fragment passes through temporary naming unchanged. -/
theorem tempBlock_struct {L R : List Name} {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (env : TyEnv) (locals : ListLocalTypes L env) (k : Nat) (body : List Stmt) (h : opBlock prog L R P body = true) :
    tempBlock prog env k body = (body, k) := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    simp [tempBlock, tempStmt_struct prog fragment env locals k s hs,
      tempBlock_struct prog fragment _ (locals.afterStmt prog _ s hs) k rest hr]
termination_by structural body
end

mutual
/-- In a program of the fragment, elaboration preserves a statement of
the fragment in a context with no owned slots. -/
theorem elabStmt_struct {L R : List Name} {P : List (Name × Ty)} (ctx : Ctx) (fragment : OpFunctions ctx.prog)
    (owned : ctx.owned = []) (locals : ListLocalTypes L ctx.env) (s : Stmt) (after : List Place)
    (h : opStmt ctx.prog L R P s = true) : elabStmt ctx s after = [s] := by
  match s with
  | .pass | .decl _ _ none => simp [elabStmt, elabStmtLive, owned, drops, dropsAfter]
  | .decl x t (some e) =>
    rcases (opStmt_decl h).2 with ⟨-, literal | blank⟩ | ⟨-, -, expr⟩
    · obtain ⟨u, es, rfl, eq, -, -, elems⟩ := opListInit_parts literal
      cases eq
      simp [elabStmt, elabStmtLive, elabExpr_listLiteral ctx owned _ u es _ elems, owned, drops, dropsAfter,
        keptSlots]
    · obtain ⟨_, -, eq, -⟩ := opBlankListDecl_parts blank
      cases eq
    · rcases expr e rfl with plain | pop
      · simp [elabStmt, elabStmtLive, elabExpr_field ctx owned _ e _ (opArg_of_expr plain.1), owned, drops,
          dropsAfter, keptSlots]
      · obtain ⟨r, args, rfl, -, ops⟩ := opListPop_args pop
        simp [elabStmt, elabStmtLive, elabExpr_listMethod ctx owned _ r "pop" args _ ops, owned, drops,
          dropsAfter, keptSlots]
  | .assign (.var x) e =>
    simp only [opStmt, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with plain | ⟨-, special⟩
    · exact assign_field ctx fragment owned x e after plain.1
    · split at special
      · obtain ⟨u, es, rfl, -, -, elems⟩ := opListLiteralValue_parts special
        exact elabStmt_listLiteralAssign ctx owned x u es after elems
      · obtain ⟨r, args, rfl, named, ops⟩ := opListPop_args special
        exact elabStmt_listMethodAssign ctx owned locals x r "pop" args after named (.inr rfl) ops
  | .assign (.index (.var x) i) e =>
    simp only [opStmt, Bool.and_eq_true] at h
    exact elabStmt_listElementAssign ctx fragment owned x i e after h.1.1.1.2 h.1.2
  | .print args =>
    simp only [opStmt, List.all_eq_true, Bool.and_eq_true] at h
    simp [elabStmt, elabStmtLive, elabPrintArgs, printOps_field ctx owned args _ args fun e mem => (h e mem).1,
      owned, drops, dropsAfter]
  | .ifElse c yes no =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, -⟩, hy⟩, hn⟩ := h
    simp [elabStmt, elabStmtLive, owned, drops, elabExpr_field ctx owned true c _ (opArg_of_expr hc),
      elabBlock_struct ctx fragment owned locals yes after hy, elabBlock_struct ctx fragment owned locals no after hn]
  | .whileLoop c body =>
    simp only [opStmt, Bool.and_eq_true] at h
    obtain ⟨⟨hc, -⟩, hb⟩ := h
    have inner := elabBlock_struct { ctx with sl := (ctx.sl.atLoop body
      after (diff (liveStmt ctx.prog ctx.sl ctx.env (.whileLoop c body) after) (tempsIn c))) }
      fragment owned locals body (diff (liveStmt ctx.prog ctx.sl ctx.env (.whileLoop c body) after) (tempsIn c)) hb
    simp only [owned] at inner
    simp [elabStmt, elabStmtLive, owned, drops, elabExpr_field ctx owned false c _ (opArg_of_expr hc), inner]
  | .expr e =>
    rcases opStmt_expr h with plain | mutation
    · simp [elabStmt, elabStmtLive, owned, drops, dropsAfter,
        elabExpr_field ctx owned true e _ (opArg_of_expr plain.1)]
    · obtain ⟨x, name, args, rfl, -, -, ops⟩ := opListMutation_args mutation
      simp [elabStmt, elabStmtLive, owned, drops, dropsAfter, elabExpr_listMethod ctx owned true x name args _ ops]
  | .ret none => simp [elabStmt, elabStmtLive]
  | .ret (some e) =>
    simp only [opStmt, Bool.and_eq_true] at h
    simp [elabStmt, elabStmtLive, elabReturn_field ctx owned e h.1]
  | .refDecl x e =>
    obtain ⟨y, rfl, -, -, -, -, notP⟩ := opStmt_refDecl h
    have arg : opArg ctx.prog P (.place (.var y)) = true := by simp [opArg, opExpr, notP]
    simp [elabStmt, elabStmtLive, owned, drops, dropsAfter, elabExpr_field ctx owned true _ _ arg]
  | .assign (.field ..) _ | .assign (.transferred _) _
  | .assign (.index (.field ..) _) _ | .assign (.index (.index ..) _) _
  | .assign (.index (.transferred _) _) _
  | .discard _ | .drop _ | .dropIfPresent _ => simp [opStmt] at h
termination_by structural s

/-- In a program of the fragment, elaboration keeps the syntax of every
statement of a block of the fragment with no owned slots, even as the
declarations change the environment of the suffix. -/
theorem elabBlock_struct {L R : List Name} {P : List (Name × Ty)} (ctx : Ctx) (fragment : OpFunctions ctx.prog)
    (owned : ctx.owned = []) (locals : ListLocalTypes L ctx.env) (body : List Stmt) (after : List Place)
    (h : opBlock ctx.prog L R P body = true) : (elabBlockLive ctx body after).2 = body := by
  match body with
  | [] => rfl
  | s :: rest =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp h
    have suffix : ListLocalTypes L (scopeAfter ctx.prog ctx.sl ctx.env s).2 :=
      locals.afterStmt ctx.prog ctx.sl s hs
    simp only [elabBlockLive]
    let next : Ctx := { ctx with
      sl := (scopeAfter ctx.prog ctx.sl ctx.env s).1
      env := (scopeAfter ctx.prog ctx.sl ctx.env s).2 }
    cases hb : bareDecl s with
    | true =>
      simp only [ite_true, List.singleton_append]
      rw [elabBlock_struct next fragment owned suffix rest after hr]
    | false =>
      simp only [Bool.false_eq_true, ite_false, elabStmtLive_snd]
      let must := mustWriteBlock (scopeAfter ctx.prog ctx.sl ctx.env s).1 rest ctx.mustWrite
      let ctx' : Ctx := { ctx with mustWrite := must }
      rw [elabStmt_struct ctx' fragment owned locals s _ hs]
      simp only [List.singleton_append]
      rw [elabBlock_struct next fragment owned suffix rest after hr]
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
theorem elabFun_struct {L R : List Name} {P : List (Name × Ty)} (prog : Program) (fragment : OpFunctions prog)
    (fd : FunDecl) (params : ∀ prm ∈ fd.params, scalarParam prm = true ∨ structParam prog prm = true)
    (fresh : ∀ prm ∈ fd.params, prm.name ∉ L)
    (h : opBlock prog L R P fd.body = true) (slots : declaredBlock fd.body = []) :
    elabFun prog fd = fd := by
  have owned := ownedParams_struct params
  have notDying : dyingParams prog fd.params = [] := by
    apply dyingParams_nil
    intro prm mem hd
    rcases params prm mem with h | h
    · obtain ⟨conv, -⟩ := scalarParam_parts h
      rw [hd] at conv
      rcases conv with c | c | c <;> cases c
    · simp only [structParam, Bool.and_eq_true] at h
      rw [hd] at h
      cases h.1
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
      scanBlock_parts_nil prog L R P h (paramEnv ps) [] (startHeld ps) []]
  simp only at params h slots owned fresh partsNil notDying
  have owned' : paramSlots [.owned, .mutable] ps = [] := owned
  have locals : ListLocalTypes L (paramEnv ps) := listLocalTypes_params ps fresh
  simp [elabFun, outResult, resNone, tempBlock_struct prog fragment _ locals 0 body h, elabBody_live, slots,
    partsNil, paramParts, MojoGrimoire.Check.union, drops, MojoGrimoire.Elab.Slots.partsIn, notDying,
    ownedSlots_eq prog ps notDying, owned']
  exact elabBlock_struct _ fragment rfl locals body _ h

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
    obtain ⟨params, fresh, -, -, body⟩ := opFun_parts (funs fd mem)
    exact elabFun_struct prog h fd params fresh body (slots fd mem)
  have sameStructs : prog.structs.map (elabStruct prog) = prog.structs := by
    conv => rhs; rw [← List.map_id prog.structs]
    exact List.map_congr_left fun sd mem => (structs sd mem).2
  cases prog with
  | mk ss fs order =>
    simp only at same sameStructs
    simp [elabProgram, same, sameStructs]

end MojoGrimoire.Soundness
