import MojoGrimoireProofs.Soundness.Ended.Uncopied

/-!
All arguments of a call in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

/-- A level of both runs. -/
theorem Sim.level {α β : Type} {Q : Post α β} {R : RetPost} {x : EvalM α} {y : Nat → EvalM β} (h : Sim t T x y s S Q R) :
    Sim t T (Interp.nested 1 x) (fun N => Interp.nested 1 (y N)) s S Q R := h.nested 1 1

omit [NoCopies prog] in
theorem evalArgs_cons (n : Nat) (prm : Param) (ps : List Param) (a : Expr) (args : List Expr) (acc : List (Pending × Expr)) (f : Name) :
    evalArgs prog (n + 1) env (prm :: ps) (a :: args) acc f = (do
      let arg ← nested 1 (prepareCallArg prog env f args (placeRef prog n env) (evalExpr prog n env · true) (evalOperand prog n env)
        (evalResult prog n env ·) (lowerResult prog n env) (loadArg prog n env) acc prm a)
      evalArgs prog n env ps args ((arg, a) :: acc) f) := by
  rw [evalArgs]
  rfl

/-- The arguments of a call: what waits to be read is what the check says. -/
theorem argsStep {f : Name} (plain : Named f) (args : List Expr) : ∀ {n : Nat} (_ : ∀ m ≤ n, ExprOk q m ∧ ResultOk q m ∧ OperandOk q m ∧ MadeOk q m)
    {ps : List Param} {g₀ : Held} (_ : Ended.params q ps = some g₀) {h h' : Held} {ls : List (Bool × Option Late)} {ms : List Name}
    (_ : arguments q h ps args = some (h', ls, ms)) {s S : St} (_ : Good s S) (_ : Scope s.store S.store h env) (acc acc' : List (Pending × Expr)),
    Sim t T (evalArgs q n env ps args acc f) (fun N => evalArgs (stripProgram q) N env ps (stripExprs args) acc' f) s S
      fun r R s' S' => ∃ qs Qs, r = acc.reverse.map (·.1) ++ qs ∧ R = acc'.reverse.map (·.1) ++ Qs ∧ Args q s'.store S'.store h' env s.store.size ps ls ms qs Qs ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  induction args with
  | nil =>
    intro n _ ps _ _ h h' ls ms k s S g sc acc acc'
    rw [arguments] at k
    cases ps with
    | cons => cases k
    | nil =>
      cases k
      cases n with
      | zero => exact Sim.fuel
      | succ n =>
        refine Sim.succ ?_
        simp only [evalArgs]
        exact Sim.nested 1 1 (.pure g ⟨[], [], by simp, by simp, .nil, .refl sc⟩)
  | cons a args ih =>
    intro n oks ps g₀ known h h' ls ms k s S g sc acc acc'
    cases ps with
    | nil => rw [arguments] at k; cases k
    | cons prm ps =>
      cases n with
      | zero => exact Sim.fuel
      | succ n =>
        refine Sim.succ ?_
        obtain ⟨c, g₁, -, known₁, known, -⟩ := params_cons known
        rw [arguments.eq_def] at k
        simp only at k
        by_cases conv : prm.conv = .mutable
        · simp only [conv, beq_self_eq_true, ite_true] at k
          by_cases is : ∃ x, a = .place (.var x)
          · obtain ⟨x, rfl⟩ := is
            simp only [Option.ite_none_left_eq_some, Option.map_eq_some_iff] at k
            obtain ⟨some, ⟨h₁, ls', ms'⟩, k, e⟩ := k
            obtain ⟨c, look⟩ := Option.isSome_iff_exists.mp (show (h.full x).isSome = true by cases o : h.full x <;> simp_all)
            obtain ⟨b, look, path, -, -, -, frame⟩ := sc.lookup look
            cases e
            have noRef : prm.conv ≠ .ref := by rw [conv]; decide
            rw [stripExprs, stripExpr, stripPlace]
            simp only [evalArgs_cons]
            refine Sim.bind (Q := fun p P s' S' => p = .arg (.place b.ref) ∧ P = .arg (.place b.ref) ∧ s' = s ∧ S' = S) (Sim.level ?_) ?_
            · simp only [prepare_frame plain noRef (a := .place (.var x)) ⟨rfl, .place _⟩, prepare_mut conv]
              refine Sim.framed _ _ ?_
              exact Sim.apart ((ownPlaceRef look n).and fun r st e => .pure (P := fun (p :
                Pending) s' => p = .arg (.place b.ref) ∧ s' = s)
                (by exact ⟨by rw [e.1], e.2⟩)) ((detPlaceRef look).bind .pure) fun p st ⟨e, e'⟩ => by
                  rw [e']; exact ⟨g, e, rfl, rfl, rfl⟩
            · rintro p P s' S' g ⟨rfl, rfl, rfl, rfl⟩
              refine (ih (fun m hm => oks m (by omega)) known k g sc _ _).weaken fun r R s' S' g ⟨qs, Qs, e, e', as, m⟩ => ?_
              exact ⟨_ :: qs, _ :: Qs, by simp [e], by simp [e'], .place conv look path frame as, m⟩
          · split at k
            · exact absurd ⟨_, rfl⟩ is
            · cases k
        · have conv' : (prm.conv == .mutable) = false := by simpa using conv
          rcases param_cases known₁ with ⟨scalar, -⟩ | ⟨c, p, ty, conv, parts, -⟩
          rotate_left
          · replace k : (lend q h c a >>= fun h => arguments q h ps args >>= fun (h, ls, ms) =>
                some (h, (false, none) :: ls, ms)) = some (h', ls, ms) := by
              simp only [ty, conv] at k
              exact k
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
            obtain ⟨h₁, k₁, ⟨h₂, ls', ms'⟩, k₂, e⟩ := k
            cases e
            rw [stripExprs]
            simp only [evalArgs_cons]
            refine Sim.bind (Sim.level (lendStep (oks n (by omega)).2.2.2 ty conv plain parts k₁ g sc (fun _ => rfl) (fun _ _ => rfl)))
              fun P P' s' S' g ⟨a, r, k', e, e', l, b, le, m⟩ => ?_
            subst e e'
            refine (ih (fun m hm => oks m (by omega)) known k₂ g m.scope _ _).weaken fun r R s' S' g ⟨qs, Qs, e, e', as, m'⟩ => ?_
            exact ⟨_ :: qs, _ :: Qs, by simp [e], by simp [e'],
              .struct (lent_param ty conv parts).2.2 (l.grown m'.grown m'.grown') b (as.from le), m.trans m'⟩
          have noStruct : ∀ s, prm.ty ≠ .struct s := by
            intro s e; simp [scalarParam, e] at scalar
          have k : (operand q h a >>= fun (h, l) => arguments q h ps args >>= fun (h, ls, ms) =>
              some (h, (prm.conv == .owned, l) :: ls, ms)) = some (h', ls, ms) := by
            simp only [conv', Bool.false_eq_true, ite_false] at k
            exact k
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
          obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls', ms'⟩, k₂, e⟩ := k
          cases e
          rw [stripExprs]
          simp only [evalArgs_cons]
          refine Sim.bind (Sim.level (argStep (fun m hm => (oks m (by omega)).1) (oks n (by omega)).2.2.1 (oks n (by omega)).2.1 (fun k e => (oks k (by omega)).2.1)
            scalar conv plain k₁ g sc (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))) fun p P s' S' g ⟨o, O, w, w', pair, m⟩ => ?_
          refine (ih (fun m hm => oks m (by omega)) known k₂ g m.scope _ _).weaken fun r R s' S' g ⟨qs,
            Qs, e, e', as, m'⟩ => ?_
          exact ⟨_ :: qs, _ :: Qs, by simp [e], by simp [e'], .value ⟨conv, scalar⟩ w w' (pair.move m') (as.from m.size), m.trans m'⟩

end MojoGrimoire.Soundness.Ended
