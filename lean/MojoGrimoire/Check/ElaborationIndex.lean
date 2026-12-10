import MojoGrimoire.Check.Elaboration

/-!
The strict index pass runs when a call occurs in a place index. Lowering
preserves those calls, and all newly generated drop destinations are named
cells or fields of `self`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

namespace IndexPreservation

mutual
theorem index_strip (i : Bool) (e : Expr) : indexCallIn i (stripExpr e) = indexCallIn i e := by
  match e with
  | .int _ | .bool _ | .str _ => rfl
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => simp [stripExpr, indexCallIn, index_strip i a]
  | .binary op a b => simp [stripExpr, indexCallIn, index_strip i a, index_strip i b]
  | .call _ es | .list _ es | .listInit _ es => simp [stripExpr, indexCallIn, indices_strip i es]
  | .place p | .copy p | .transfer p => simp [stripExpr, indexCallIn, indexAt_strip p]
  | .method p _ es => simp [stripExpr, indexCallIn, indexAt_strip p, indices_strip i es]
termination_by structural e

theorem indices_strip (i : Bool) (es : List Expr) : indexCallsIn i (stripExprs es) = indexCallsIn i es := by
  match es with
  | [] => rfl
  | e :: rest => simp [stripExprs, indexCallsIn, index_strip i e, indices_strip i rest]
termination_by structural es

theorem indexAt_strip (p : Place) : indexCallAt (stripPlace p) = indexCallAt p := by
  match p with
  | .var _ => rfl
  | .field q _ | .transferred q => simp [stripPlace, indexCallAt, indexAt_strip q]
  | .index q e => simp [stripPlace, indexCallAt, indexAt_strip q, index_strip true e]
termination_by structural p
end

theorem index_eq {a b : Expr} (h : stripExpr a = stripExpr b) :
    indexCallIn false a = indexCallIn false b := by rw [← index_strip false a, h, index_strip]

theorem indices_eq {as bs : List Expr} (h : stripExprs as = stripExprs bs) :
    indexCallsIn false as = indexCallsIn false bs := by rw [← indices_strip false as, h, indices_strip]

theorem indexAt_eq {p q : Place} (h : stripPlace p = stripPlace q) :
    indexCallAt p = indexCallAt q := by rw [← indexAt_strip p, h, indexAt_strip]

def NoIndexCalls (ps : List Place) := ∀ p ∈ ps, indexCallAt p = false

theorem noIndexCalls_union {a b : List Place} (ha : NoIndexCalls a) (hb : NoIndexCalls b) :
    NoIndexCalls (union a b) := by
  intro p h
  simp only [union, List.mem_append, List.mem_filter] at h
  rcases h with h | ⟨h, _⟩
  · exact ha p h
  · exact hb p h

mutual
theorem noIndexCalls_declared (s : Stmt) : NoIndexCalls (declared s) := by
  match s with
  | .ifElse _ a b => exact noIndexCalls_union (noIndexCalls_declaredBlock a) (noIndexCalls_declaredBlock b)
  | .whileLoop _ body => exact noIndexCalls_declaredBlock body
  | .decl x t e => simp only [declared]; split <;> simp [NoIndexCalls, indexCallAt]
  | .assign .. | .refDecl .. | .expr _ | .print _ | .discard _ | .pass | .drop _ | .dropIfPresent _ | .ret _ =>
    simp [declared, NoIndexCalls]

theorem noIndexCalls_declaredBlock (b : List Stmt) : NoIndexCalls (declaredBlock b) := by
  match b with
  | [] => simp [declaredBlock, NoIndexCalls]
  | s :: rest => exact noIndexCalls_union (noIndexCalls_declared s) (noIndexCalls_declaredBlock rest)
end

theorem index_append (a b : List Stmt) : indexCallBlock (a ++ b) = (indexCallBlock a || indexCallBlock b) := by
  induction a with
  | nil => simp [indexCallBlock]
  | cons s rest ih => simp [indexCallBlock, ih, Bool.or_assoc]

theorem index_dropList {l : List Place} (h : NoIndexCalls l) (ifPresent : Place → Bool) :
    indexCallBlock (l.map fun p => if ifPresent p then .dropIfPresent p else .drop p) = false := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    have hp := h p List.mem_cons_self
    have hr : NoIndexCalls rest := fun q hq => h q (List.mem_cons_of_mem p hq)
    cases hv : ifPresent p <;> simp [indexCallBlock, indexCallStmt, hv, hp, ih hr]

theorem index_drops {owned : List Place} (h : NoIndexCalls owned) (d : List Place) (ifPresent : Place → Bool) :
    indexCallBlock (drops owned d ifPresent) = false := by
  unfold drops
  refine index_dropList (ifPresent := ifPresent) ?_
  intro p hp
  exact h p (List.mem_filter.mp (List.mem_filter.mp hp).1).1

theorem index_dropsAfter (ctx : Ctx) (h : NoIndexCalls ctx.owned) (kept d : List Place)
    (ifPresent : Place → Bool) :
    indexCallBlock (dropsAfter ctx kept d ifPresent) = false := by
  unfold dropsAfter
  split <;> simp [index_drops h, index_append]

theorem index_assign (ctx : Ctx) (h : NoIndexCalls ctx.owned) (p : Place) (e : Expr) (after : List Place) :
    indexCallBlock (elabAssign ctx p e after) = indexCallStmt (.assign p e) := by
  simp only [elabAssign]
  split <;> simp [indexCallBlock, indexCallStmt, index_append, index_drops h,
    index_dropsAfter ctx h,
    index_eq (stripExpr_beforeStore ..), index_eq (stripExpr_buildInPlace ..),
    index_eq (stripExpr_elabExpr ..), indexAt_eq (stripPlace_elabPlace ..)]

mutual
theorem index_elabStmt (ctx : Ctx) (h : NoIndexCalls ctx.owned) (s : Stmt) (after : List Place) :
    indexCallBlock (elabStmt ctx s after) = indexCallStmt s := by
  match s with
  | .ifElse _ _ _ | .whileLoop _ _ =>
    simp [elabStmt, elabStmtLive, indexCallBlock, indexCallStmt, index_append, index_drops h,
      index_elabBlockLive _ h, index_eq (stripExpr_elabExpr ..)]
  | .ret value =>
    cases value <;> simp [elabStmt, elabStmtLive, indexCallBlock, indexCallStmt, index_eq (stripExpr_elabReturn ..)]
  | .pass | .drop _ | .dropIfPresent _ => simp [elabStmt, elabStmtLive, indexCallBlock, indexCallStmt]
  | .decl x t init =>
    cases init <;> simp [elabStmt, elabStmtLive, indexCallBlock, indexCallStmt, index_dropsAfter ctx h,
      index_eq (stripExpr_elabExpr ..)]
  | .assign p e => simp [elabStmt, elabStmtLive, index_assign ctx h]
  | .refDecl .. | .expr _ | .discard _ =>
    simp [elabStmt, elabStmtLive, indexCallBlock, indexCallStmt, index_dropsAfter ctx h,
      index_eq (stripExpr_elabExpr ..)]
  | .print _ =>
    simp [elabStmt, elabStmtLive, elabPrintArgs, indexCallBlock, indexCallStmt, index_dropsAfter ctx h,
      indices_eq (stripExprs_elabPrintOps ..)]

theorem index_elabBlockLive (ctx : Ctx) (h : NoIndexCalls ctx.owned) (b : List Stmt) (after : List Place) :
    indexCallBlock (elabBlockLive ctx b after).2 = indexCallBlock b := by
  match b with
  | [] => simp [elabBlockLive, indexCallBlock]
  | s :: rest =>
    simp only [elabBlockLive, indexCallBlock, index_append]
    rw [index_elabBlockLive {ctx with sl := (scopeAfter ctx.prog ctx.sl ctx.env s).1, env := (scopeAfter ctx.prog ctx.sl ctx.env s).2} h rest after]
    cases hb : bareDecl s with
    | true => simp [indexCallBlock]
    | false =>
      simp only [Bool.false_eq_true, ite_false, elabStmtLive_snd]
      let must := mustWriteBlock (scopeAfter ctx.prog ctx.sl ctx.env s).1 rest ctx.mustWrite
      let ctx' : Ctx := { ctx with mustWrite := must }
      rw [index_elabStmt (ctx := ctx') h s]
end

theorem noIndexCalls_flatMap (l : List Place) (sl : Slots) (h : NoIndexCalls l)
    (hp : NoIndexCalls sl.parts) :
    NoIndexCalls (l.flatMap fun p => p :: sl.partsUnder (splitPlace p).1) := by
  intro q hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, hpm, hq⟩ := hq
  rw [List.mem_cons] at hq
  rcases hq with hqp | hq
  · rw [hqp]
    exact h p hpm
  · exact hp q (List.mem_filter.mp hq).1

theorem noIndexCalls_foldField (p : Place) (path : Path) (h : indexCallAt p = false) :
    indexCallAt (path.foldl .field p) = false := by
  induction path generalizing p with
  | nil => exact h
  | cons f t ih => exact ih (.field p f) (by simpa [indexCallAt] using h)

theorem noIndexCalls_partPlace (x : Name) (path : Path) : indexCallAt (partPlace x path) = false :=
  noIndexCalls_foldField (.var x) path rfl

theorem noIndexCalls_orderedParts (prog : Program) (raw : List (Name × Ty × Path)) :
    NoIndexCalls (orderedParts prog raw) := by
  intro q hq
  unfold orderedParts at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨x, _, hx⟩ := hq
  cases hfind : raw.find? (fun r => r.1 == x) with
  | none => simp [hfind] at hx
  | some r =>
    obtain ⟨_, _, _⟩ := r
    simp only [hfind, List.mem_map] at hx
    obtain ⟨path, _, rfl⟩ := hx
    exact noIndexCalls_partPlace x path

theorem noIndexCalls_assignedParts (prog : Program) (env : TyEnv) (params : List Param)
    (body : List Stmt) : NoIndexCalls (assignedParts prog env params body) :=
  noIndexCalls_orderedParts prog _

theorem index_elabBody (prog : Program) (sl : Slots) (env : TyEnv) (params : List Place)
    (hp : NoIndexCalls params) (hparts : NoIndexCalls sl.parts) (body : List Stmt)
    (entry : List Place) :
    indexCallBlock (elabBody prog sl env params body entry) = indexCallBlock body := by
  have hd : NoIndexCalls (declaredBlock body).reverse := fun p h => noIndexCalls_declaredBlock body p (List.mem_reverse.mp h)
  have hdecl : NoIndexCalls (union params (declaredBlock body).reverse) := noIndexCalls_union hp hd
  have howned : NoIndexCalls
      ((union params (declaredBlock body).reverse).flatMap
        fun p => p :: sl.partsUnder (splitPlace p).1) :=
    noIndexCalls_flatMap _ sl hdecl hparts
  have horph : NoIndexCalls (sl.parts.filter fun q =>
      !(union params (declaredBlock body).reverse).any fun p => (splitPlace p).1 == (splitPlace q).1) :=
    fun q hq => hparts q (List.mem_filter.mp hq).1
  have hall : NoIndexCalls
      ((sl.parts.filter fun q =>
          !(union params (declaredBlock body).reverse).any fun p =>
            (splitPlace p).1 == (splitPlace q).1) ++
        (union params (declaredBlock body).reverse).flatMap
          fun p => p :: sl.partsUnder (splitPlace p).1) := by
    intro q hq
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact horph q h
    · exact howned q h
  simp only [elabBody, index_append, index_drops hall, Bool.false_or]
  exact index_elabBlockLive
    ⟨prog, sl,
      (sl.parts.filter fun q =>
          !(union params (declaredBlock body).reverse).any fun p =>
            (splitPlace p).1 == (splitPlace q).1) ++
        (union params (declaredBlock body).reverse).flatMap
          fun p => p :: sl.partsUnder (splitPlace p).1,
      env,
      (sl.parts.filter fun q =>
          !(union params (declaredBlock body).reverse).any fun p =>
            (splitPlace p).1 == (splitPlace q).1) ++
        params.flatMap fun p => p :: sl.partsUnder (splitPlace p).1,
      false, []⟩ hall _ _

theorem index_tempDecls (ds : List (Nat × Ty)) : indexCallBlock (tempDecls ds) = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [tempDecls, List.map_cons, List.reverse_cons, index_append] at *
    simp [ih, indexCallBlock, indexCallStmt]

theorem index_withTemps (s : Stmt) (acc : Temps) : indexCallBlock (withTemps s acc).1 = indexCallStmt s := by
  simp [withTemps, index_append, index_tempDecls, indexCallBlock]

mutual
theorem index_tempStmt (prog : Program) (env : TyEnv) (k : Nat) (s : Stmt) :
    indexCallBlock (tempStmt prog env k s).1 = indexCallStmt s := by
  match s with
  | .decl _ _ (some _) | .refDecl .. | .expr _ | .discard _ | .ret (some _) =>
    simp [tempStmt, index_withTemps, indexCallStmt, index_eq (stripExpr_tempExpr ..)]
  | .assign .. => simp [tempStmt, index_withTemps, indexCallStmt, index_eq (stripExpr_tempExpr ..),
      indexAt_eq (stripPlace_tempPlace ..)]
  | .print _ => simp [tempStmt, index_withTemps, indexCallStmt, indices_eq (stripExprs_tempArgs ..)]
  | .ifElse .. | .whileLoop .. =>
    simp [tempStmt, index_append, index_tempDecls, indexCallBlock, indexCallStmt,
      index_eq (stripExpr_tempExpr ..), index_tempBlock]
  | .decl _ _ none | .ret none | .pass | .drop _ | .dropIfPresent _ => simp [tempStmt, indexCallBlock]

theorem index_tempBlock (prog : Program) (env : TyEnv) (k : Nat) (b : List Stmt) :
    indexCallBlock (tempBlock prog env k b).1 = indexCallBlock b := by
  match b with
  | [] => simp [tempBlock, indexCallBlock]
  | s :: rest => simp [tempBlock, indexCallBlock, index_append, index_tempStmt, index_tempBlock]
end

end IndexPreservation

open IndexPreservation

/-- Skipping the entry drop of the out result keeps the index calls. -/
theorem indexCallBlock_skipEntry (r : Name) (b : List Stmt) :
    indexCallBlock (skipEntry r b) = indexCallBlock b := by
  induction b with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | drop p =>
      cases p with
      | var x =>
        simp only [skipEntry]
        split <;> simp [indexCallBlock, indexCallStmt, indexCallAt, ih]
      | field q f => rfl
      | index q i => rfl
      | transferred q => rfl
    | _ => rfl

/-- The strict pass for calls in an index runs on precisely the same
programs before and after the elaborator has inserted ownership operations. -/
theorem indexedCalls_elabProgram (prog : Program) : indexedCalls (elabProgram prog) = indexedCalls prog := by
  have hf (fd : FunDecl) : indexCallBlock (elabFun prog fd).body = indexCallBlock fd.body := by
    have hp : NoIndexCalls (ownedParams fd.params).reverse := by
      intro p h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      rfl
    have ho : NoIndexCalls (outResult fd) := by
      intro p h
      unfold outResult at h
      split at h
      · simp at h
      · obtain ⟨x, -, heq⟩ := List.mem_map.mp h
        rw [← heq]
        rfl
    have hp' : NoIndexCalls ((ownedParams fd.params).reverse ++ outResult fd) := by
      intro p h
      simp only [List.mem_append] at h
      rcases h with h | h
      · exact hp p h
      · exact ho p h
    have hparts : NoIndexCalls (assignedParts prog (paramEnv fd.params) fd.params fd.body) :=
      noIndexCalls_assignedParts prog _ _ _
    let parts := assignedParts prog (paramEnv fd.params) fd.params fd.body
    let slots : Slots := slotsOf none parts fd.params
    let keptExpr := slots.kept ++ outResult fd ++ paramParts [.out] fd.params parts
    have hcanon : indexCallBlock (elabBody prog ({ slots with kept := keptExpr } : Slots)
        (paramEnv fd.params) ((ownedParams fd.params).reverse ++ outResult fd)
        ((tempBlock prog (paramEnv fd.params) 0 fd.body).1)
        (paramParts [.owned, .mutable] fd.params parts)) =
        indexCallBlock ((tempBlock prog (paramEnv fd.params) 0 fd.body).1) :=
      index_elabBody prog _ _ _ hp' hparts _ _
    cases h : fd.resultOut with
    | none =>
      simp only [elabFun, h]
      change indexCallBlock (elabBody prog ({ slots with kept := keptExpr } : Slots) (paramEnv fd.params)
        ((ownedParams fd.params).reverse ++ outResult fd) ((tempBlock prog (paramEnv fd.params) 0 fd.body).1)
        (paramParts [.owned, .mutable] fd.params parts)) = indexCallBlock fd.body
      rw [hcanon, index_tempBlock]
    | some po =>
      simp only [elabFun, h]
      change indexCallBlock (skipEntry po.name (elabBody prog
        ({ slots with kept := keptExpr } : Slots) (paramEnv fd.params)
        ((ownedParams fd.params).reverse ++ outResult fd)
        ((tempBlock prog (paramEnv fd.params) 0 fd.body).1)
        (paramParts [.owned, .mutable] fd.params parts))) = indexCallBlock fd.body
      rw [indexCallBlock_skipEntry, hcanon, index_tempBlock]
  have hd (sd : StructDecl) (b : List Stmt) : indexCallBlock (elabDeinit prog sd b) = indexCallBlock b := by
    have hp : NoIndexCalls ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1)) := by
      intro p h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl
    have hparts : NoIndexCalls ([] : List Place) := fun p h => absurd h (List.not_mem_nil)
    let self : Param := ⟨.deinit, "self", .struct sd.name⟩
    have hcanon : indexCallBlock (elabBody prog (slotsOf (some (sd.fields.map (·.1))) [] [self])
        (paramEnv [self]) ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1))
        ((tempBlock prog (paramEnv [self]) 0 b).1)) = indexCallBlock ((tempBlock prog (paramEnv [self]) 0 b).1) :=
      index_elabBody prog _ _ _ hp hparts _ _
    change indexCallBlock (elabBody prog (slotsOf (some (sd.fields.map (·.1))) [] [self])
        (paramEnv [self]) ((sd.fields.filter (needsDrop ·.2)).map (.field (.var "self") ·.1))
        ((tempBlock prog (paramEnv [self]) 0 b).1)) = indexCallBlock b
    rw [hcanon, index_tempBlock]
  simp [indexedCalls, elabProgram, elabStruct, Option.any_map, Function.comp_def, hf, hd]

end MojoGrimoire.Check
