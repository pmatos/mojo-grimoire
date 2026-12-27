import MojoGrimoireProofs.Soundness.PrintItems
import MojoGrimoireProofs.Soundness.Ended.PrintLine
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

/-- What an operand shows. -/
def Shows (v : String ⊕ (Value × Option Bool)) (w : Value) : Prop := Flat w ∧ ∃ m, v = .inr (w.narrow, m)

/-- Whether an operand holds a literal. -/
def isLiteral : Operand → Bool
  | .literal .. => true
  | _ => false

/-- How `print` reads the operand of an item. -/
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

/-- The values that show as flat ones can be written, and are their narrow forms. -/
theorem shows_values {vs : List Written} {ws : List Value} (e : Each Shows vs ws) :
    vs.map Written.value = ws.map Value.narrow ∧ ∀ v ∈ vs, Writes v.value := by
  induction e with
  | nil => exact ⟨rfl, nofun⟩
  | cons sh _ ih =>
    obtain ⟨f, m, rfl⟩ := sh
    refine ⟨by rw [List.map_cons, ih.1]; rfl, fun v mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr f.narrow
    · exact ih.2 v mem

/-- The arguments of `print` are evaluated in turn and then read in turn. -/
theorem writtenArgsStep {n : Nat} (O : OperandOk q n) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'') (g : Good s S) (sc : Scope s.store S.store h env)
    (call : GetterCall) (call' : Nat → GetterCall) :
    Sim t T (Interp.writtenArgs env (evalOperand q n env) (loadOperand q n env) args call)
      (fun N => Interp.writtenArgs env (evalOperand (stripProgram q) N env) (loadOperand (stripProgram q) N env) (stripExprs args) (call' N)) s S
      fun vs Vs s' S' => (∃ ws, Each Shows vs ws ∧ Each Shows Vs ws) ∧ Moves h h'' env s.store S.store s'.store S'.store := by
  obtain ⟨early, left⟩ := writtenArgs_turns env (evalOperand q n env) (loadOperand q n env) args call
  obtain ⟨early', right⟩ := Classical.skolem.mp fun N =>
    writtenArgs_turns env (evalOperand (stripProgram q) N env) (loadOperand (stripProgram q) N env) (stripExprs args) (call' N)
  refine Sim.unraised ?_ left right
  have item {operand : Expr → EvalM Operand} {a : Expr} (no : ∀ t, a ≠ .str t) :
      printItem operand a = (do Pure.pure (a, .inr (← operand a))) := by
    simp only [printItem, printPart_operand operand no, bind_assoc, pure_bind]
  refine (operandsStep O (At := fun x o => x.2 = .inr o) args k (fun a _ _ _ _ _ _ acc _ => ⟨⟨_, item (operand_plain acc).1.1, fun _ => rfl⟩,
    _, fun _ => item (operand_plain acc).2.1, fun _ => rfl⟩) g sc).bind fun os Os s' S' g ⟨ps, m⟩ => ?_
  have ranks := ps.ranks (rank := (partRank ·.2)) fun x o e r => by simp only [e]; exact r
  simp only [ranks.1, ranks.2, ite_true]
  refine (loadsStep (P := Shows) (P' := Shows) (fun a A g sc p k => by rw [a, A]; exact simPart g sc p k n) ps g m.scope k').weaken
    fun vs Vs s'' S'' g₂ ⟨⟨ws, _, _, e, E⟩, e', f⟩ => ?_
  subst e'
  exact ⟨⟨ws, e, E⟩, m.trans f.moves⟩

/-- Both runs send the same parts of the line, which takes one more cell in each. -/
theorem lineStep {vs Vs : List Written} {ws : List Value} (e : Each Shows vs ws) (E : Each Shows Vs ws) (g : Good s S)
    (sc : Scope s.store S.store h env) (call : GetterCall) (call' : Nat → GetterCall) :
    Sim t T (writeLine call 1 (lineValues vs)) (fun N => writeLine (call' N) 1 (lineValues Vs)) s S
      fun _ _ s' S' => Moves h h env s.store S.store s'.store S'.store := by
  have same : lineValues Vs = lineValues vs := by unfold lineValues; rw [(shows_values e).1, (shows_values E).1]
  obtain ⟨sent, -, run⟩ := lineSent (lineValues_writes (shows_values e).2)
  have blank : isStruct lineLeft = false → Plain lineLeft := nofun
  have good := g.push blank blank
  rw [same]
  intro d
  refine ⟨0, ?_⟩
  have own : Writable (s.at t d) := ⟨s.quiet.readOnly, rfl, s.noneLeft⟩
  have other (D : Nat) : Writable (S.at T D) := ⟨S.quiet.readOnly, rfl, S.noneLeft⟩
  rcases run s.output s.system with ⟨output, system, -, still, ends⟩ | ⟨w, output, system, ends⟩
  · rw [ends call (s.at t d) own rfl rfl]
    exact .ok (s := { s with store := s.store.push lineLeft, output, system, noneLeft := still s.noneLeft })
      (S := { S with store := S.store.push lineLeft, output, system, noneLeft := still s.noneLeft })
      ⟨rfl, rfl, good.size, good.left, good.right⟩ (push_moves g sc _ _)
      fun N D _ _ => ends (call' N) (S.at T D) (other D) g.output.symm g.system.symm
  · obtain ⟨store, first⟩ := ends call (s.at t d) own rfl rfl
    rw [first]
    refine .hard trivial fun N D _ _ => ?_
    obtain ⟨store', second⟩ := ends (call' N) (S.at T D) (other D) g.output.symm g.system.symm
    exact ⟨_, second, rfl, rfl⟩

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

/-- `print` writes the same in both runs, and leaves only flat values to end. -/
theorem printLineStep {n : Nat} (O : OperandOk q n) {args : List Expr} {ls : List (Option Late)}
    (k : written q h args = some (h', ls)) (k' : loads ls h' = some h'') (g : Good s S) (sc : Scope s.store S.store h env)
    (call : GetterCall) (call' : Nat → GetterCall) : Sim t T (printLine env (evalOperand q n env) (loadOperand q n env) args call)
      (fun N => printLine env (evalOperand (stripProgram q) N env) (loadOperand (stripProgram q) N env) (stripExprs args) (call' N)) s S
      fun r r' s' S' => (∀ v ∈ writtenTemps r, Flat v) ∧ (∀ v ∈ writtenTemps r', Flat v) ∧ Moves h h'' env s.store S.store s'.store S'.store := by
  simp only [printLine_plain (written_unmarked k).1, printLine_plain (written_unmarked k).2]
  refine Sim.bind (Sim.turn g) fun _ _ _ _ _ ⟨e, e'⟩ => ?_
  subst e e'
  refine (writtenArgsStep O k k' g sc call call').bind fun vs Vs s' S' g₁ ⟨⟨ws, e, E⟩, m⟩ => ?_
  refine (lineStep e E g₁ m.scope call call').bind fun _ _ s'' S'' g₂ m' => ?_
  exact .pure g₂ ⟨writtenTemps_flat e, writtenTemps_flat E, m.trans m'⟩

end MojoGrimoire.Soundness.Ended
