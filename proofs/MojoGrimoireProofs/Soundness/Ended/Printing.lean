import MojoGrimoireProofs.Soundness.Ended.Sequences

/-!
What `print` writes in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

omit [NoCopies q] in
theorem operand_plain {e : Expr} {l : Option Late} (acc : operand q h e = some (h', l)) :
    ((∀ t, e ≠ .str t) ∧ ∀ f, e ≠ .funRef f) ∧ (∀ t, stripExpr e ≠ .str t) ∧ ∀ f, stripExpr e ≠ .funRef f := by
  cases operand_cases acc with
  | place => simp [stripExpr]
  | last => simp [stripExpr]
  | ends => simp [stripExpr]
  | @value _ a _ is _ strip way =>
    rw [strip]
    refine ⟨?_, ?_⟩
    · rcases way with rfl | ⟨_, _, _, rfl⟩
      · cases is <;> simp
      · simp
    · cases is <;> simp [stripExpr]

/-- How `writtenParts` evaluates an operand. -/
def partOf (operand : Expr → EvalM Operand) (e : Expr) : EvalM (String ⊕ Operand) := match e with
  | .str t => Pure.pure (Sum.inl t)
  | a => do Pure.pure (Sum.inr (← operand a))

theorem partOf_operand {operand : Expr → EvalM Operand} {e : Expr} (no : ∀ t, e ≠ .str t) :
    partOf operand e = (do Pure.pure (Sum.inr (← operand e))) := by
  unfold partOf; split
  · exact absurd rfl (no _)
  · rfl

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

/-- Whether an operand holds a literal. -/
def isLiteral : Operand → Bool
  | .literal .. => true
  | _ => false

/-- How `writtenParts` reads the operand of an item. -/
theorem shownPart_eq (o : Operand) : ∃ made : Option Bool, ∀ load : Operand → EvalM Value, ∃ rest : Value → EvalM (String ⊕ (Value × Option Bool)),
    shownPart load (.inr o) = readOf load o >>= rest ∧ ∀ v, Flat v → rest v = Pure.pure (.inr (v.narrow, made)) := by
  by_cases loc : ∃ r, o = .loc r
  · obtain ⟨r, rfl⟩ := loc
    exact ⟨none, fun load => ⟨_, rfl, fun v f => by rw [f.shown, lift_pure, pure_bind]⟩⟩
  · refine ⟨some (isLiteral o), fun load => ?_⟩
    have e : readOf load o = load o := by
      unfold readOf; split
      · exact absurd ⟨_, rfl⟩ loc
      · rfl
    have e' : shownPart load (.inr o) = (do
        let made ← load o
        let v := (← shownList made).narrow
        Pure.pure (.inr (v, if made matches .view .. then none else some (isLiteral o)))) := by
      cases o <;> first | rfl | exact absurd ⟨_, rfl⟩ loc
    rw [e, e']
    refine ⟨_, rfl, fun v f => ?_⟩
    rw [f.shown, lift_pure, pure_bind]
    cases v <;> first | rfl | (simp [Flat] at f; done)

/-- An operand of `print` is read alike in both runs. -/
theorem simPart {l : Option Late} {o O : Operand} {g : Held} (good : Good s S) (sc : Scope s.store S.store h env)
    (p : Pair s.store S.store g env l o O) (k : afterLoad l h = some h') (n : Nat) :
    Sim t T (shownPart (loadOperand q n env) (.inr o)) (fun N => shownPart (loadOperand prog N env) (.inr O)) s S fun a A s' S' =>
      (∃ w, Flat w ∧ Shows a w ∧ Shows A w) ∧ S' = S ∧ Fewer h h' env S.store s.store s'.store := by
  obtain ⟨made, left⟩ := shownPart_eq o
  obtain ⟨made', right⟩ := shownPart_eq O
  obtain ⟨rest, e, out⟩ := left (loadOperand q n env)
  obtain ⟨rest', right⟩ := Classical.skolem.mp fun N => right (loadOperand prog N env)
  rw [e]
  simp only [fun N => (right N).1]
  refine (simReadOf good sc p k n).bind fun v w s' S' g ⟨e, f, e', fewer⟩ => ?_
  subst e
  rw [out v f]
  simp only [fun N => (right N).2 v f]
  exact .pure g ⟨⟨v, f, ⟨f, _, rfl⟩, f, _, rfl⟩, e', fewer⟩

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
      turn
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
  simp only [pure_bind, bind_pure]
  rfl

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
  refine (operandsStep O (At := fun x o => x = .inr o) args k (fun a _ _ _ _ _ _ acc _ => ⟨⟨_, partOf_operand (operand_plain acc).1.1, fun _ => rfl⟩,
    _, fun _ => partOf_operand (operand_plain acc).2.1, fun _ => rfl⟩) g sc).bind fun os Os s' S' g ⟨ps, m⟩ => ?_
  have ranks := ps.ranks (rank := partRank) fun x o e r => by subst e; exact r
  simp only [loadFirst_two ranks.1, loadFirst_two ranks.2]
  refine (loadsStep (P := Shows) (P' := Shows) (fun a A g sc p k => by subst a A; exact simPart g sc p k n) ps g m.scope k').bind
    fun vs Vs s'' S'' g₂ ⟨⟨ws, _, _, e, E⟩, e', f⟩ => ?_
  subst e'
  obtain ⟨made, w, flat⟩ := writtenEnd_flat e
  obtain ⟨made', w', flat'⟩ := writtenEnd_flat E
  rw [w call]
  simp only [w']
  exact .pure g₂ ⟨rfl, flat, flat', m.trans f.moves⟩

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

/-- The turn of the only thread does not end. -/
theorem Sim.turn (g : Good s S) {R : RetPost} :
    Sim t T Interp.turn (fun _ => Interp.turn) s S (fun _ _ s' S' => s' = s ∧ S' = S) R :=
  fun _ => ⟨0, .ok g ⟨rfl, rfl⟩ fun _ _ _ _ => rfl⟩

theorem Sim.emit {text : String} (g : Good s S) {Q : Post Unit Unit} {R : RetPost}
    (next : Q () () { s with output := s.output.push text } { S with output := S.output.push text }) :
    Sim t T (Interp.emit text) (fun _ => Interp.emit text) s S Q R := fun _ => ⟨0,
  .ok (s := { s with output := s.output.push text }) (S := { S with output := S.output.push text })
    ⟨by simp only [g.output], g.system, g.size, g.left, g.right⟩ next fun _ _ _ _ => rfl⟩

end MojoGrimoire.Soundness.Ended
