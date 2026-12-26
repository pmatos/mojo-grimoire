import MojoGrimoireProofs.Soundness.OutputWrites
import MojoGrimoireProofs.Soundness.Ended.Writers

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
      let w ← writtenParts operand load args call .buffer
      writeText 1 (w.1 " " "\n")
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
  simp only [outputNumber, pure_bind, Bool.false_eq_true, ite_false]

/-- The rank of what `writtenParts` reads. -/
def partRank : String ⊕ Operand → Nat | .inr o => o.rank | .inl _ => 2

/-- The end of `writtenParts` for `print`: the text that the values write, and the temporaries among them. -/
def writtenEnd (call : GetterCall) (vs : List Written) : EvalM ((String → String → String) × List Value) := do
  let parts ← vs.mapM fun v => writtenText call .buffer v.value
  Pure.pure (fun sep stop => TextLayout.text {} sep stop parts, writtenTemps vs)

theorem writtenParts_eq {operand : Expr → EvalM Operand} {load : Operand → EvalM Value} {args : List Expr} {call : GetterCall}
    (e : splitLayout args = (none, args)) : writtenParts operand load args call .buffer = (do
      let os ← args.mapM (partOf operand)
      let vs ← loadFirst partRank (shownPart load) os (stage := fun
        | .inr o => do Pure.pure ((← stageWith call o).map Sum.inr)
        | .inl _ => Pure.pure none)
      writtenEnd call vs) := by
  have sink : (Sink.buffer != Sink.text) = true := rfl
  unfold writtenParts
  rw [e]
  simp only [sink, ite_true, pure_bind, Interp.writtenArgs, bind_assoc]
  rfl

/-- The temporaries among flat values are flat. -/
theorem writtenTemps_flat {vs : List Written} {ws : List Value} (e : Each Shows vs ws) : ∀ v ∈ writtenTemps vs, Flat v := by
  intro v hv
  have flat : ∀ m v, Sum.inr (v, m) ∈ vs → Flat v := by
    clear hv
    induction e with
    | nil => simp
    | cons sh _ ih =>
      obtain ⟨f, m, rfl⟩ := sh
      intro m' v hv
      cases hv with
      | head => exact f.narrow
      | tail _ hv => exact ih m' v hv
  simp only [writtenTemps, List.mem_append, List.mem_filterMap] at hv
  rcases hv with ⟨a, m, e⟩ | ⟨a, m, e⟩ <;>
  · split at e
    · split at e
      · cases e; exact flat _ _ m
      · cases e
    · cases e

omit [NoCopies q] [NoCopies prog] in
/-- Both runs write the same texts for the same values. -/
theorem simTexts {vs Vs : List Written} {ws : List Value} (e : Each Shows vs ws) (E : Each Shows Vs ws) (call : GetterCall)
    (call' : Nat → GetterCall) : ∀ {s S : St}, Good s S → Scope s.store S.store h env →
    Sim t T (vs.mapM fun v => writtenText call .buffer v.value) (fun N => Vs.mapM fun v => writtenText (call' N) .buffer v.value) s S
      fun a A s' S' => a = A ∧ Moves h h env s.store S.store s'.store S'.store := by
  induction e generalizing Vs with
  | nil => cases E; intro s S g sc; exact .pure g ⟨rfl, .refl sc⟩
  | cons sh _ ih =>
    obtain ⟨f, m, rfl⟩ := sh
    cases E with
    | cons sh' E =>
      obtain ⟨-, m', rfl⟩ := sh'
      intro s S g sc
      simp only [List.mapM_cons]
      refine (simText f.narrow g sc call call').bind fun a A s' S' g' ⟨e, e', m₁⟩ => ?_
      subst e e'
      refine (ih E g' m₁.scope).bind fun a A s'' S'' g'' ⟨e, m₂⟩ => ?_
      subst e
      exact .pure g'' ⟨rfl, m₁.trans m₂⟩

/-- What `print` writes and what it leaves to end. -/
theorem writtenStep {n : Nat} (O : OperandOk q n) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'') (g : Good s S) (sc : Scope s.store S.store h env)
    (call : GetterCall) (call' : Nat → GetterCall) : Sim t T (writtenParts (evalOperand q n env) (loadOperand q n env) args call .buffer)
      (fun N => writtenParts (evalOperand (stripProgram q) N env) (loadOperand (stripProgram q) N env) (stripExprs args) (call' N) .buffer) s S
      fun r r' s' S' => r.1 = r'.1 ∧ (∀ v ∈ r.2, Flat v) ∧ (∀ v ∈ r'.2, Flat v) ∧ Moves h h'' env s.store S.store s'.store S'.store := by
  simp only [writtenParts_eq (written_layout k).1, writtenParts_eq (written_layout k).2]
  refine (operandsStep O (At := fun x o => x = .inr o) args k (fun a _ _ _ _ _ _ acc _ => ⟨⟨_, partOf_operand (operand_plain acc).1.1, fun _ => rfl⟩,
    _, fun _ => partOf_operand (operand_plain acc).2.1, fun _ => rfl⟩) g sc).bind fun os Os s' S' g ⟨ps, m⟩ => ?_
  have ranks := ps.ranks (rank := partRank) fun x o e r => by subst e; exact r
  simp only [loadFirst_two ranks.1, loadFirst_two ranks.2]
  refine (loadsStep (P := Shows) (P' := Shows) (fun a A g sc p k => by subst a A; exact simPart g sc p k n) ps g m.scope k').bind
    fun vs Vs s'' S'' g₂ ⟨⟨ws, _, _, e, E⟩, e', f⟩ => ?_
  subst e'
  unfold writtenEnd
  refine (simTexts e E call call' g₂ f.scope).bind fun a A s₃ S₃ g₃ ⟨same, m₃⟩ => ?_
  subst same
  exact .pure g₃ ⟨rfl, writtenTemps_flat e, writtenTemps_flat E, (m.trans f.moves).trans m₃⟩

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

/-- Both runs write the same text to outputs that hold the same. -/
theorem Sim.writeText {text : String} (g : Good s S) {Q : Post Unit Unit} {R : RetPost}
    (next : ∀ output system (left : NothingLeft system), Q () () { s with output, system, noneLeft := left } { S with output, system, noneLeft := left }) :
    Sim t T (Interp.writeText 1 text) (fun _ => Interp.writeText 1 text) s S Q R := by
  intro d
  refine ⟨0, ?_⟩
  rcases writeText_ends text s.output s.system with ⟨output, system, _, still, ends⟩ | ⟨_, _, ends⟩
  · rw [ends (s.at t d) rfl rfl]
    exact .ok (s := { s with output, system, noneLeft := still s.noneLeft }) (S := { S with output, system, noneLeft := still s.noneLeft }) ⟨rfl, rfl, g.size, g.left, g.right⟩
      (next output system (still s.noneLeft)) fun _ D _ _ => ends (S.at T D) g.output.symm g.system.symm
  · rw [ends (s.at t d) rfl rfl]
    exact .hard trivial fun _ D _ _ => ⟨_, ends (S.at T D) g.output.symm g.system.symm, g.output, g.system⟩

end MojoGrimoire.Soundness.Ended
