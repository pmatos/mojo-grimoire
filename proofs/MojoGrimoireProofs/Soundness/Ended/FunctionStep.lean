import MojoGrimoireProofs.Soundness.Ended.Bind

/-!
The body of a function in both runs, given what holds of its blocks.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- A body, whose `return` ends it. -/
theorem Sim.caught {x : EvalM Result} {y : Nat → EvalM Result} {Q R : RetPost} (sim : Sim t T x y s S Q R) :
    Sim t T (do let d := (← get).depth
                tryCatch x fun | .returned r => do modify ({ · with depth := d }); Pure.pure r | e => throw e)
      (fun N => do let d := (← get).depth
                   tryCatch (y N) fun | .returned r => do modify ({ · with depth := d }); Pure.pure r | e => throw e) s S
      fun r r' s' S' => Q r r' s' S' ∨ R r r' s' S' := by
  have run (x : EvalM Result) (s : St) (t : Thunk (List Name)) (d : Nat) : (do
      let d := (← get).depth
      tryCatch x fun | .returned r => do modify ({ · with depth := d }); Pure.pure r | e => throw e : EvalM Result).solo (s.at t d) =
      match x.solo (s.at t d) with
      | (.error (.returned r), m) => (.ok r, { m with depth := d })
      | p => p := by
    rw [runReadBind]
    change (tryCatch x _ : EvalM Result).solo (s.at t d) = _
    rw [runTryCatch]
    case exits => exact fun _ => rfl
    generalize x.solo (s.at t d) = p
    obtain ⟨r, m⟩ := p
    cases r with
    | ok a => rfl
    | error e => cases e <;> rfl
  intro d
  obtain ⟨K, h⟩ := sim d
  refine ⟨K, ?_⟩
  rw [run]
  generalize x.solo (s.at t d) = p at h ⊢
  cases h with
  | fuel => exact .fuel
  | stuck h =>
    refine .stuck fun N D hN hD => ?_
    obtain ⟨w, M, e⟩ := h N D hN hD
    exact ⟨w, M, by rw [run, e]⟩
  | ok g k h => exact .ok g (.inl k) fun N D hN hD => by rw [run, h N D hN hD]
  | returned g k h =>
    refine .ok g (.inr k) fun N D hN hD => ?_
    obtain ⟨D', e⟩ := h N D hN hD
    rw [run, e]
    rfl
  | @hard e m k h =>
    cases e with
    | returned r => exact k.elim
    | _ =>
      refine .hard k fun N D hN hD => ?_
      obtain ⟨M, e, rest⟩ := h N D hN hD
      exact ⟨M, by rw [run, e], rest⟩

omit [NoCopies q] in
theorem bodyStep {n : Nat} (B : ∀ m < n, BlockOk q m) {body : List Stmt} {a : After}
    (k : block q κ.exit h body = some a) (fine : ∀ h', a = some h' → ends κ.exit h' = true) (g : Good s S)
    (sc : Scope s.store S.store h κ.bound) (i : In κ (frameMark :: κ.bound)) (f : Frame κ s.store S.store) :
    Sim t T (runBody q n false κ.bound body) (fun N => runBody (stripProgram q) N false κ.bound (stripBlock body)) s S (Back κ s.store S.store) := by
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    refine Sim.succ ?_
    unfold runBody
    refine (Sim.caught (Q := Back κ s.store S.store) (R := Back κ s.store S.store) (Sim.level ?_)).weaken fun _ _ _ _ _ b => b.elim id id
    refine Sim.bind (B n (by omega) k g (.mark _ rfl sc) i f) fun e E s' S' g
      ⟨h', eq, e', _, sc', i', f', le⟩ => ?_
    subst e'
    have same := Ctx.ends i' sc' (fine h' eq)
    refine Sim.bindLeft (ownDestroyOwned q n sc'.fit.1 (fun _ h => h) g.left) fun _ st p => ?_
    obtain ⟨St', d, P⟩ := detDestroyOwned (T := T) (stripProgram q) sc'.fit.2 (L :=
        Owned E) (fun _ h => h) g.right
    refine Sim.bindRight d ?_
    refine .pure ⟨g.output, g.system, p.size.trans (g.size.trans P.size.symm), p.plain g.left, P.plain g.right⟩ ?_
    exact Purged.back i'.owned ⟨le, .none, rfl, rfl, flat_none, same, f'⟩ p P

omit [NoCopies q] in
theorem funStep {n : Nat} (B : ∀ m < n, BlockOk q m) : FunOk q (n + 1) := by
  intro env h fd ms as s S t T fin fin' raised raised' Q _ fine given all nodup g sc last
  refine Sim.succ ?_
  simp only [function, Bool.and_eq_true] at fine
  obtain ⟨⟨origin, own⟩, body⟩ := fine
  obtain ⟨g₀, params⟩ : ∃ g₀, Ended.params q fd.params = some g₀ := by
    cases e : Ended.params q fd.params with
    | none => rw [e] at body; cases body
    | some g₀ => exact ⟨g₀, rfl⟩
  rw [params, Option.bind_some] at body
  have origin : fd.origin.isSome = false := by simpa using origin
  have noOut : fd.params.find? (·.conv == .out) = none := List.find?_eq_none.mpr fun prm hp => by simpa using params_ins params prm hp
  have ⟨⟨gather, maker⟩, constant⟩ : (isGather fd.name = false ∧ isCopyMaker fd.name = false) ∧
      isConstantMaker fd.name = false := by simpa using own
  have plain (as : List Arg) : (isGather fd.name || givesCopy fd as) = false := by simp [gather, givesCopy_none maker]
  have plain' (as : List Arg) : (isGather fd.name || givesCopy (stripFun fd) as) = false := plain as
  unfold callFun
  simp only [plain, plain', bodyProgram, show (stripFun fd).name = fd.name from rfl, constant, Bool.false_eq_true, ite_false]
  refine Sim.level (Sim.releasing ?_)
  refine Sim.bind (registerOk given params g ⟨rfl, rfl, rfl⟩) fun xs Xs s S _ ⟨e₀, e₁, e₂, given⟩ => ?_
  subst e₀ e₁ e₂
  refine Sim.bind (bindOk given params all nodup g sc) fun e E s₁ S₁ g₁ ⟨eq, b⟩ => ?_
  subst eq
  have small : ∀ l ∈ mutCells (fd.params.map (·.conv == .mutable)) E, l < s.store.size := fun l hl => by
    obtain ⟨x, hx, b', look, -, rfl⟩ := b.muts l hl
    obtain ⟨b₀, look', -, -, mem, -⟩ := sc.lookup (all x hx)
    rw [look] at look'; cases look'
    exact sc.lt _ mem
  let κ : Ctx := ⟨s.store, S.store, ⟨fd.params.map (·.conv == .mutable), none⟩, frameMark.2, E, b.named, by simp [b.length], small, g.size, nofun⟩
  have inside : In κ (frameMark :: E) := by
    have ins : ∀ p ∈ frameMark :: E, p.2.conv ≠ some .out := List.forall_mem_cons.mpr ⟨nofun, b.ins⟩
    refine ⟨?_, ?_, ⟨[], rfl⟩, fun p hp out => absurd out (ins p hp), nofun, List.pairwise_of_forall_mem_list fun p hp _ _ out => ins p hp out.1⟩
    · intro l hl
      have : cells (frameMark :: E) = cells E := cells_mark _ E
      rw [this] at hl
      exact b.cells l hl
    · rintro l ⟨p, hp, o, e⟩
      cases hp with
      | head => cases o
      | tail _ hp => exact b.owned l ⟨p, hp, o, e⟩
  have frame : Frame κ s₁.store S₁.store :=
    ⟨b.grown.but, b.grown'.but, fun l lt _ _ => b.left l lt, fun l lt _ _ => b.right l lt⟩
  have run : Sim t T (runBody q n false E fd.body) (fun N => runBody (stripProgram q) N false E (stripFun fd).body) s₁ S₁
      (Back κ s₁.store S₁.store) := by
    split at body
    · cases body
    · rename_i k
      exact bodyStep (κ := κ) B k (fun h' e => by cases e) g₁ b.scope inside frame
    · rename_i h' k
      exact bodyStep (κ := κ) B k (fun h'' e => by cases e; exact body) g₁ b.scope inside frame
  have origin' : (stripFun fd).origin.isSome = false := origin
  rw [origin, origin']
  refine Sim.bind (Sim.releasing run.leaving) fun r r' s₂ S₂ g₂ ⟨le, w, e, e', f, same, fr⟩ => ?_
  subst e e'
  rw [outResult_none noOut, outResult_none (fd := stripFun fd) noOut]
  simp only [lift_pure, pure_bind]
  have inHeld : ∀ l ∈ κ.cells, l ∈ held h env := by
    intro l hl
    obtain ⟨x, hx, b', look, -, rfl⟩ := b.muts l hl
    obtain ⟨b₀, look', -, -, -, hc, -⟩ := sc.lookup (all x hx)
    rw [look] at look'; cases look'
    exact hc rfl
  have m : Moves h h env s.store S.store s₂.store S₂.store := by
    have grown : Grown s.store s₂.store := fr.grown.all
    have grown' : Grown S.store S₂.store := fr.grown'.all
    refine ⟨sc.keep grown grown' fun l hl => ?_, fun _ h => h, grown, grown', fun l lt no => fr.left l lt (fun h => no (inHeld l h)) nofun,
      fun l lt no => fr.right l lt (fun h => no (inHeld l h)) nofun⟩
    by_cases mem : l ∈ κ.cells
    · exact same.1 l mem
    · obtain ⟨v, f, a, a'⟩ := sc.same l hl
      have lt := sc.lt l (held_sub sc l hl)
      exact ⟨v, f, (fr.left l lt mem nofun).trans a, (fr.right l (g.size ▸ lt) mem nofun).trans a'⟩
  exact (last w s₂ S₂ f g₂ m).up.bind fun _ _ s₃ S₃ g₃ k => .pure g₃ k

end MojoGrimoire.Soundness.Ended
