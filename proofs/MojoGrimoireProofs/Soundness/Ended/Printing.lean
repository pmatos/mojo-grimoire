import MojoGrimoireProofs.Soundness.Ended.CallArguments

/-!
What `print` writes in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

omit [NoCopies q] in
theorem operand_plain {e : Expr} {l : Option Late} (acc : operand q h e = some (h', l)) :
    ((∀ t, e ≠ .str t) ∧ ∀ f, e ≠ .funRef f) ∧ (∀ t, stripExpr e ≠ .str t) ∧ ∀ f, stripExpr e ≠ .funRef f := by
  rcases operand_cases acc with ⟨x, rfl, -⟩ | ⟨x, d, ds, p, ps, rfl, -⟩ | ⟨x, pre, early, post, rfl, -⟩ | ⟨-, -, a, is, -, strip, way⟩
  · simp [stripExpr]
  · simp [stripExpr]
  · simp [stripExpr]
  · rw [strip]
    refine ⟨?_, ?_⟩
    · rcases way with rfl | ⟨_, _, _, rfl⟩
      · cases is <;> simp
      · simp
    · cases is <;> simp [stripExpr]

/-- The operands of `print` in both runs. -/
inductive Opers (S : Array Value) (h : Held) (env : Env) : List (Option Late) → List (String ⊕ Operand) → List (String ⊕ Operand) → Prop
  | nil : Opers S h env [] [] []
  | cons {l : Option Late} {o O : Operand} {ls : List (Option Late)} {os Os : List (String ⊕ Operand)} : Pair S h env l o O →
      Opers S h env ls os Os → Opers S h env (l :: ls) (.inr o :: os) (.inr O :: Os)

/-- How `writtenParts` evaluates an operand. -/
def partOf (operand : Expr → EvalM Operand) (e : Expr) : EvalM (String ⊕ Operand) := match e with
  | .str t => Pure.pure (Sum.inl t)
  | a => do Pure.pure (Sum.inr (← operand a))

theorem partOf_operand {operand : Expr → EvalM Operand} {e : Expr} (no : ∀ t, e ≠ .str t) :
    partOf operand e = (do Pure.pure (Sum.inr (← operand e))) := by
  unfold partOf; split
  · exact absurd rfl (no _)
  · rfl

omit [NoCopies q] in
theorem partsStep {n : Nat} (O : OperandOk q n) (args : List Expr) : ∀ {h h' : Held} {ls : List (Option Late)}
    (_ : written q h args = some (h', ls)) {s S : St} (_ : Good s S) (_ : Scope s.store S.store h env),
    Sim t T (args.mapM (partOf (evalOperand q n env))) (fun N => (stripExprs args).mapM (partOf (evalOperand (stripProgram q) N env))) s S
      fun os Os s' S' => Opers S'.store h' env ls os Os ∧ Moves h h' env s.store S.store s'.store S'.store := by
  induction args with
  | nil =>
    intro h h' ls k s S g sc
    rw [written] at k; cases k
    rw [stripExprs]
    simp only [List.mapM_nil]
    exact .pure g ⟨.nil, .refl sc⟩
  | cons a args ih =>
    intro h h' ls k s S g sc
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls'⟩, k₂, e⟩ := k
    cases e
    rw [stripExprs]
    simp only [List.mapM_cons, partOf_operand (operand_plain k₁).1.1, partOf_operand (operand_plain k₁).2.1, bind_assoc, pure_bind]
    refine (O k₁ g sc).bind fun o o' s' S' g ⟨p, m⟩ => ?_
    refine (ih k₂ g m.scope).bind fun os Os s' S' g ⟨ps, m'⟩ => ?_
    exact .pure g ⟨.cons (p.move m') ps, m.trans m'⟩

/-- How `writtenParts` reads an operand. -/
def shownPart (load : Operand → EvalM Value) : String ⊕ Operand → EvalM (String ⊕ (Value × Option Bool))
  | .inl t => Pure.pure (Sum.inl t)
  | .inr (.loc r) => do Pure.pure (.inr ((← shownList (← readRef r)).narrow, none))
  | .inr o => do
    let made ← load o
    let v := (← shownList made).narrow
    Pure.pure (.inr (v, if made matches .view .. then none else some (o matches .literal ..)))

/-- What an operand shows. -/
def Shows (v : String ⊕ (Value × Option Bool)) (w : Value) : Prop := Flat w ∧ ∃ m, v = .inr (w.narrow, m)

theorem detPart {O : Operand} {w : Value} (r : Readable S.store O w) :
    ∃ V, Det T (fun n => shownPart (loadOperand prog n env) (.inr O)) S V S ∧ Shows V w := by
  have load := detLoad (T := T) (env := env) (prog := prog) r
  obtain ⟨f, rfl | ⟨r, rfl, path, cell⟩⟩ := r
  · refine ⟨.inr (w.narrow, some false), load.bind ?_, f, _, rfl⟩
    simp only [f.shown]
    cases w <;> first | (simp [Flat] at f; done) | exact .pure
  · refine ⟨.inr (w.narrow, none), (detRead path cell f true).det.bind ?_, f, _, rfl⟩
    rw [f.shown]; simp only [pure_bind]; exact .pure

theorem ownPart {l : Option Late} {o O : Operand} {g : Held} (sc : Scope s.store S.store h env)
    (p : Pair S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Own t (shownPart (loadOperand prog n env) (.inr o)) s fun v s' =>
      ∃ w, Readable S.store O w ∧ Shows v w ∧ Fewer h h' env S.store s.store s'.store := by
  have load := ownLoad (t := t) (prog := prog) sc p k n
  have after (o : Operand) (e : ∀ r, o ≠ .loc r) (load : Own t (loadOperand prog n env o) s fun w s' =>
      Readable S.store O w ∧ Fewer h h' env S.store s.store s'.store) : Own t (shownPart (loadOperand prog n env) (.inr o)) s fun v s' =>
      ∃ w, Readable S.store O w ∧ Shows v w ∧ Fewer h h' env S.store s.store s'.store := by
    have : shownPart (loadOperand prog n env) (.inr o) = (do
        let made ← loadOperand prog n env o
        let v := (← shownList made).narrow
        Pure.pure (.inr (v, if made matches .view .. then none else some (o matches .literal ..)))) := by
      cases o <;> first | rfl | exact absurd rfl (e _)
    rw [this]
    refine (load).and fun w st ⟨r, f⟩ => ?_
    rw [r.1.shown]; simp only [pure_bind]
    exact .pure ⟨w, r, ⟨r.1, _, rfl⟩, f⟩
  cases l with
  | none =>
    obtain ⟨w, f, rfl, -⟩ := id p
    exact after _ (by simp) load
  | some l =>
    obtain ⟨b, look, path, rfl, rfl | ⟨rfl, e⟩⟩ := id p
    · exact after _ (by simp) load
    · simp only [afterLoad, Late.load, Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨_, k, k'⟩ := k
      obtain ⟨rfl, k⟩ := read_some k
      obtain ⟨b', look', -, -, -, hc, -⟩ := sc.lookup k
      rw [look] at look'; cases look'
      obtain ⟨w, f, a, a'⟩ := sc.same _ (hc rfl)
      rw [e] at k'
      simp only [Ended.drops, List.foldlM_nil, Option.pure_def, Option.some.injEq] at k'
      subst k'
      refine (detRead path a f true).own.and fun w' st eq => ?_
      obtain ⟨rfl, eq⟩ := eq
      have eq : st = s.store := congrArg St.store eq
      subst eq
      rw [f.shown]; simp only [pure_bind]
      exact .pure ⟨_, ⟨f, .inr ⟨_, rfl, path, a'⟩⟩, ⟨f, _, rfl⟩, .refl sc⟩

/-- The values that the operands show. -/
theorem ownShown {ls : List (Option Late)} {os Os : List (String ⊕ Operand)} {g : Held} (ps : Opers S.store g env ls os Os) (n : Nat) :
    ∀ {h h' : Held} {s : St} (_ : Scope s.store S.store h env) (_ : loads ls h = some h'),
    Own t (os.mapM (shownPart (loadOperand prog n env))) s fun vs s' =>
      ∃ ws, Each Shows vs ws ∧ Each (fun O w => ∃ o, O = Sum.inr o ∧ Readable S.store o w) Os ws ∧
        Fewer h h' env S.store s.store s'.store := by
  induction ps with
  | nil =>
    intro h h' s sc k
    cases k
    rw [List.mapM_nil]
    exact .pure ⟨[], .nil, .nil, .refl sc⟩
  | @cons l o O ls os Os p _ ih =>
    intro h h' s sc k
    rw [loads_cons, Option.bind_eq_some_iff] at k
    obtain ⟨h₁, k, k'⟩ := k
    rw [List.mapM_cons]
    refine (ownPart sc p k n).and fun v st ⟨w, r, sh, f⟩ => ?_
    refine (ih f.scope k').and fun vs st' ⟨ws, e, e', f'⟩ => ?_
    exact .pure ⟨w :: ws, .cons sh e, .cons ⟨O, rfl, r⟩ e', f.trans f'⟩

theorem detShown {Os : List (String ⊕ Operand)} {ws : List Value} (e : Each (fun O w => ∃ o, O = Sum.inr o ∧ Readable S.store o w) Os ws)
    : ∃ Vs, Det T (fun n => Os.mapM (shownPart (loadOperand prog n env))) S Vs S ∧ Each Shows Vs ws := by
  induction e with
  | nil => exact ⟨[], by simp only [List.mapM_nil]; exact .pure, .nil⟩
  | cons r _ ih =>
    obtain ⟨O, rfl, r⟩ := r
    obtain ⟨V, d, sh⟩ := detPart (T := T) (env := env) (prog := prog) r
    obtain ⟨Vs, d', e⟩ := ih
    exact ⟨V :: Vs, by simp only [List.mapM_cons]; exact d.bind (d'.bind .pure), .cons sh e⟩

omit [NoCopies q] in
theorem written_layout {args : List Expr} {ls : List (Option Late)} (k : written q h args = some (h', ls)) :
    splitLayout args = (none, args) ∧ splitLayout (stripExprs args) = (none, stripExprs args) := by
  cases args with
  | nil => exact ⟨rfl, rfl⟩
  | cons a args =>
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, k₁, -⟩ := k
    have := operand_plain k₁
    refine ⟨?_, ?_⟩
    · unfold splitLayout; split
      · rename_i e; exact absurd (List.cons.inj e).1 (this.1.2 _)
      · rfl
    · rw [stripExprs]; unfold splitLayout; split
      · rename_i e; exact absurd (List.cons.inj e).1 (this.2.2 _)
      · rfl

/-- No mark of a layout or of an output comes first in `args`. -/
def Unmarked (args : List Expr) : Prop := ∀ f rest, args ≠ .funRef f :: rest

omit [NoCopies q] in
theorem written_unmarked {args : List Expr} {ls : List (Option Late)} (k : written q h args = some (h', ls)) :
    Unmarked args ∧ Unmarked (stripExprs args) := by
  cases args with
  | nil => exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩
  | cons a args =>
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, k₁, -⟩ := k
    have := operand_plain k₁
    refine ⟨fun f _ e => this.1.2 f (List.cons.inj e).1, fun f _ e => ?_⟩
    rw [stripExprs] at e
    exact this.2.2 f (List.cons.inj e).1

/-- A `print` with no mark writes one line to the output of the program. -/
theorem printLine_unmarked {operand : Expr → EvalM Operand} {load : Operand → EvalM Value} {args : List Expr} {call : GetterCall}
    (plain : Unmarked args) : printLine operand load args call = (do
      let w ← writtenParts operand load args call
      emit (w.1 " " "\n")
      Pure.pure w.2) := by
  have output : splitOutput args = (args, none) := by
    unfold splitOutput; split
    · exact absurd rfl (plain _ _)
    · rfl
  have direct : writesDirectly args = false := by
    unfold writesDirectly; split
    · exact absurd rfl (plain _ _)
    · rfl
  unfold printLine
  rw [output, direct]
  simp only [outputNumber, writeText, pure_bind, Bool.false_eq_true, ite_false]

/-- The rank of what `writtenParts` reads. -/
def partRank : String ⊕ Operand → Nat | .inr o => o.rank | .inl _ => 2

/-- The end of `writtenParts`: the text that the values write, and the temporaries among them. -/
def writtenEnd (call : GetterCall) (layout : Option TextLayout) (vs : List (String ⊕ (Value × Option Bool))) :
    EvalM ((String → String → String) × List Value) := do
  let made (literal : Bool) := vs.filterMap fun
    | .inr (v, some l) => if l == literal then some v else none
    | _ => none
  let parts ← vs.mapM fun
    | .inl t => Pure.pure t
    | .inr (v, _) => writeValue call v
  Pure.pure (fun sep stop => (layout.getD {}).text sep stop parts, made false ++ made true)

theorem writtenParts_eq {operand : Expr → EvalM Operand} {load : Operand → EvalM Value} {args : List Expr} {call : GetterCall}
    (e : splitLayout args = (none, args)) : writtenParts operand load args call = (do
      let os ← args.mapM (partOf operand)
      let vs ← loadFirst partRank (shownPart load) os (stage := fun
        | .inr o => do Pure.pure ((← stageWith call o).map Sum.inr)
        | .inl _ => Pure.pure none)
      writtenEnd call none vs) := by
  unfold writtenParts
  rw [e]
  simp only [Bool.false_eq_true, ite_false, pure_bind, bind_pure]
  rfl

theorem Opers.ranks {S : Array Value} {ls : List (Option Late)} {os Os : List (String ⊕ Operand)} (ps : Opers S h env ls os Os) :
    (os.all (partRank · == 2) = true) ∧ Os.all (partRank · == 2) = true := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p _ ih =>
    rw [List.all_cons, List.all_cons, ih.1, ih.2, Bool.and_true, Bool.and_true]
    exact ⟨beq_iff_eq.mpr p.ranks.1, beq_iff_eq.mpr p.ranks.2.1⟩

theorem loadFirst_two {α β : Type} {rank : α → Nat} {load : α → EvalM β} {xs : List α} {stage : α → EvalM (Option α)}
    (all : xs.all (rank · == 2) = true) : loadFirst rank load xs (stage := stage) = xs.mapM load := by
  unfold loadFirst
  simp only [all, ite_true]

theorem writtenEnd_flat {vs : List (String ⊕ (Value × Option Bool))} {ws : List Value} (e : Each Shows vs ws) :
    ∃ made, (∀ call, writtenEnd call none vs =
      Pure.pure (fun sep stop => TextLayout.text {} sep stop (ws.map fun w => w.narrow.show), made)) ∧ ∀ v ∈ made, Flat v := by
  have parts (call : GetterCall) : (vs.mapM fun | .inl t => Pure.pure t | .inr (v, _) => writeValue call v : EvalM (List String)) =
      Pure.pure (ws.map fun w => w.narrow.show) := by
    induction e with
    | nil => rfl
    | cons sh _ ih =>
      obtain ⟨f, m, rfl⟩ := sh
      rw [List.mapM_cons, ih]
      simp only [f.narrow.written, pure_bind, List.map_cons]
  unfold writtenEnd
  simp only [parts, pure_bind]
  refine ⟨_, fun _ => rfl, fun v hv => ?_⟩
  have flat : ∀ m v, Sum.inr (v, m) ∈ vs → Flat v := by
    clear parts hv
    induction e with
    | nil => simp
    | cons sh _ ih =>
      obtain ⟨f, m, rfl⟩ := sh
      intro m' v hv
      cases hv with
      | head => exact f.narrow
      | tail _ hv => exact ih m' v hv
  simp only [List.mem_append, List.mem_filterMap] at hv
  rcases hv with ⟨a, m, e⟩ | ⟨a, m, e⟩ <;>
  · split at e
    · split at e
      · cases e; exact flat _ _ m
      · cases e
    · cases e

/-- What `print` writes and what it leaves to end. -/
theorem writtenStep {n : Nat} (O : OperandOk q n) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'') (g : Good s S) (sc : Scope s.store S.store h env)
    (call : GetterCall) (call' : Nat → GetterCall) : Sim t T (writtenParts (evalOperand q n env) (loadOperand q n env) args call)
      (fun N => writtenParts (evalOperand (stripProgram q) N env) (loadOperand (stripProgram q) N env) (stripExprs args) (call' N)) s S
      fun r r' s' S' => r.1 = r'.1 ∧ (∀ v ∈ r.2, Flat v) ∧ (∀ v ∈ r'.2, Flat v) ∧ Moves h h'' env s.store S.store s'.store S'.store := by
  simp only [writtenParts_eq (written_layout k).1, writtenParts_eq (written_layout k).2]
  refine (partsStep O args k g sc).bind fun os Os s' S' g ⟨ps, m⟩ => ?_
  simp only [loadFirst_two ps.ranks.1, loadFirst_two ps.ranks.2]
  refine Sim.bindLeft (ownShown ps n m.scope k') fun vs st ⟨ws, e, e', f⟩ => ?_
  obtain ⟨Vs, d, E⟩ := detShown (T := T) (env := env) (prog := stripProgram q) e'
  refine Sim.bindRight d ?_
  obtain ⟨made, w, flat⟩ := writtenEnd_flat e
  obtain ⟨made', w', flat'⟩ := writtenEnd_flat E
  rw [w call]
  simp only [w']
  exact .pure (f.good g rfl rfl) ⟨rfl, flat, flat', m.trans f.moves⟩

theorem destroyWritten_flat {vs : List Value} (flat : ∀ v ∈ vs, Flat v) (call : GetterCall) : destroyWritten call vs = Pure.pure () := by
  unfold destroyWritten
  have : ∀ v ∈ vs.reverse, Flat v := fun v hv => flat v (List.mem_reverse.mp hv)
  revert this
  generalize vs.reverse = us
  intro this
  induction us with
  | nil => rfl
  | cons u us ih =>
    change (destroyWith call u >>= fun _ => us.forM (destroyWith call)) = _
    rw [(this u (.head _)).destroyWith, pure_bind]
    exact ih fun v hv => this v (.tail _ hv)

theorem Sim.emit {text : String} (g : Good s S) {Q : Post Unit Unit} {R : RetPost}
    (next : Q () () { s with output := s.output.push text } { S with output := S.output.push text }) :
    Sim t T (Interp.emit text) (fun _ => Interp.emit text) s S Q R := fun _ => ⟨0,
  .ok (s := { s with output := s.output.push text }) (S := { S with output := S.output.push text })
    ⟨by simp only [g.output], g.system, g.size, g.left, g.right⟩ next fun _ _ _ _ => rfl⟩

end MojoGrimoire.Soundness.Ended
