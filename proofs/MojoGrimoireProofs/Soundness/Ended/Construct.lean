import MojoGrimoireProofs.Soundness.Ended.FieldReads
import MojoGrimoireProofs.Soundness.Ended.InitCall

/-!
A new struct is the same in both runs, built field by field or by its initializer.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q]

omit [NoCopies q] in
theorem partsOf_more : ∀ {n : Nat} {ty : Ty} {p : Parts}, partsOf q n ty = some p → partsOf q (n + 1) ty = some p
  | 0, _, _, k => by cases k
  | n + 1, ty, p, k => by
    have fields : ∀ {fs : List (Name × Ty)} {c : Name} {p : Parts}, fieldParts (partsOf q n) c fs = some p → fieldParts (partsOf q (n + 1)) c fs = some p := by
      intro fs
      induction fs with
      | nil => exact fun k => k
      | cons f fs ih =>
        intro c p k
        rw [fieldParts] at k ⊢
        obtain ⟨a, ka, k⟩ := Option.bind_eq_some_iff.mp k
        obtain ⟨r, kr, rfl⟩ := Option.map_eq_some_iff.mp k
        rw [partsOf_more ka, ih kr]; rfl
    rw [partsOf.eq_def] at k ⊢
    simp only at k ⊢
    split at k
    · exact k
    · exact k
    · obtain ⟨sd, plain, k⟩ := Option.bind_eq_some_iff.mp k
      simp only [plain]
      exact fields k
    · cases k

omit [NoCopies q] in
theorem scalar_parts {n : Nat} {ty : Ty} {p : Parts} (k : partsOf q n ty = some p) : ((ty = .int ∨ ty = .bool) ∧ p = .leaf true) ∨ ∃ s, ty = .struct s := by
  cases n with
  | zero => cases k
  | succ n =>
    rw [partsOf.eq_def] at k
    simp only at k
    split at k
    · cases k; exact .inl ⟨.inl rfl, rfl⟩
    · cases k; exact .inl ⟨.inr rfl, rfl⟩
    · exact .inr ⟨_, rfl⟩
    · cases k

/-- How the operand of a field is evaluated: that of an optional value is held by its hidden list. -/
def fieldOperand (c : Name) (operand : Expr → EvalM Operand) (e : Expr) : EvalM Operand :=
  if isOptionalName c then Operand.held <$> operand e else operand e

theorem Pair.held {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) : o.held = o ∧ O.held = O := by
  cases l with
  | none =>
    obtain ⟨w, -, rfl, rfl | ⟨_, rfl, -⟩⟩ := p <;> exact ⟨rfl, rfl⟩
  | some l =>
    obtain ⟨_, _, -, -, rfl, rfl | ⟨rfl, -⟩⟩ := p <;> exact ⟨rfl, rfl⟩

theorem Sim.fieldOperand {c : Name} {x : Expr → EvalM Operand} {y : Nat → Expr → EvalM Operand} {a b : Expr} {Q : Post Operand Operand}
    (sim : Sim t T (x a) (fun N => y N b) s S Q) (keep : ∀ {o o' s' S'}, Q o o' s' S' → o.held = o ∧ o'.held = o') :
    Sim t T (fieldOperand c x a) (fun N => fieldOperand c (y N) b) s S Q := by
  unfold Ended.fieldOperand
  split
  · simp only [map_eq_pure_bind]
    refine sim.bind fun o o' s' S' g p => ?_
    rw [(keep p).1, (keep p).2]
    exact .pure g p
  · exact sim

omit [NoCopies q] in
/-- The operands of the fields are evaluated in turn. -/
theorem fieldsStep {n : Nat} (O : OperandOk q n) (M : ∀ m < n, MadeOk q m) {c d : Name} (args : List Expr) :
    ∀ {fs : List (Name × Ty)} {h h' : Held} {ls : List (Option Late)} {p : Parts} (made Made : List (Operand × Expr))
    (_ : fields q h fs args = some (h', ls)) (_ : fieldParts (partsOf q q.structs.length) c fs = some p) {s S : St} (_ : Good s S)
    (_ : Scope s.store S.store h env),
    Sim t T (operandsReleasing.go env (fieldOperand d (evalOperand q n env)) args made)
      (fun N => operandsReleasing.go env (fieldOperand d (evalOperand (stripProgram q) N env)) (stripExprs args) Made) s S
      fun os Os s' S' => ∃ xs Xs, os = made.reverse.map (·.1) ++ xs ∧ Os = Made.reverse.map (·.1) ++ Xs ∧ Built s'.store S'.store h' env c p fs ls xs Xs ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  induction args with
  | nil =>
    intro fs h h' ls p made Made k parts s S g sc
    rw [fields.eq_def] at k
    simp only at k
    split at k
    · rename_i e
      cases k
      obtain rfl := List.isEmpty_iff.mp e
      cases parts
      rw [stripExprs]
      simp only [operandsReleasing.go]
      exact .pure g ⟨[], [], by simp, by simp, .nil, .refl sc⟩
    · cases k
  | cons a args ih =>
    intro fs h h' ls p made Made k parts s S g sc
    cases fs with
    | nil => rw [fields.eq_def] at k; cases k
    | cons f fs =>
    obtain ⟨f, ty⟩ := f
    rw [fieldParts] at parts
    obtain ⟨b, kb, parts⟩ := Option.bind_eq_some_iff.mp parts
    obtain ⟨r, kr, rfl⟩ := Option.map_eq_some_iff.mp parts
    rw [stripExprs]
    simp only [operandsReleasing.go]
    rcases scalar_parts kb with ⟨ty', rfl⟩ | ⟨c', rfl⟩
    · have k : (do let (h, l) ← operand q h a; let (h, ls) ← fields q h fs args; some (h, l :: ls)) = some (h', ls) := by
        rw [fields.eq_def] at k
        rcases ty' with rfl | rfl <;> exact k
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls'⟩, k₂, e⟩ := k
      cases e
      refine (Sim.releasing (Sim.fieldOperand (O k₁ g sc) fun p => p.1.held)).bind fun o o' s' S' g ⟨p, m⟩ => ?_
      refine (ih ((o, a) :: made) ((o', stripExpr a) :: Made) k₂ kr g m.scope).weaken fun os Os s' S' g ⟨xs, Xs, e, e', b, m'⟩ => ?_
      exact ⟨o :: xs, o' :: Xs, by simp [e], by simp [e'], .value ty' (p.move m') b, m.trans m'⟩
    · have k : (do let h ← Ended.made q h c' a; let (h, ls) ← fields q h fs args; some (h, none :: ls)) = some (h', ls) := by
        rw [fields.eq_def] at k; exact k
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨h₁, k₁, ⟨h₂, ls'⟩, k₂, e⟩ := k
      cases e
      have whole {v : Value} := partsOf_whole (v := v) kb
      have kb := partsOf_more kb
      have one : Sim t T (evalOperand q n env a) (fun N => evalOperand (stripProgram q) N env (stripExpr a)) s S fun o o' s' S' =>
          ∃ v, o = .val v ∧ o' = .val v ∧ isStruct v = true ∧ Fits b v ∧ Moves h h₁ env s.store S.store s'.store S'.store := by
        obtain ⟨as, is, named, strip⟩ := made_shape k₁
        cases n with
        | zero => simp only [evalOperand]; exact Sim.fuel
        | succ n =>
          refine Sim.succ ?_
          have sim := M n (Nat.lt_succ_self n) (t := t) (T := T) false false k₁ kb g sc
          have left : evalOperand q (n + 1) env a = nested 1 (do Pure.pure (.ofResult (← evalResult q n env a))) := by
            cases is with
            | call => exact (evalOperand_computed (.call (lateGetter_of_none q named.1)) n env false).1
            | ends => exact (evalOperand_computed (.call (lateGetter_of_none q named.1)) n env false).2 _ _ _ (made_same k₁)
          have right (N : Nat) : evalOperand (stripProgram q) (N + 1) env (stripExpr a) =
              nested 1 (do Pure.pure (.ofResult (← evalResult (stripProgram q) N env (stripExpr a)))) := by
            rw [strip]
            exact (evalOperand_computed (.call (lateGetter_of_none _ named.1)) N env false).1
          rw [left]; simp only [right]
          refine Sim.nested 1 1 (sim.bind fun r r' s' S' g ⟨v, e, e', is, fits, m⟩ => ?_)
          subst e e'
          exact .pure g ⟨v, rfl, rfl, is, fits, m⟩
      refine (Sim.releasing (Sim.fieldOperand one fun p => by obtain ⟨_, rfl, rfl, -⟩ := p; exact ⟨rfl, rfl⟩)).bind fun o o' s' S' g ⟨v, e, e', is, fits, m⟩ => ?_
      subst e e'
      refine (ih ((.val v, a) :: made) ((.val v, stripExpr a) :: Made) k₂ kr g m.scope).weaken fun os Os s' S' g ⟨xs, Xs, e, e', b, m'⟩ => ?_
      exact ⟨.val v :: xs, .val v :: Xs, by simp [e], by simp [e'], .struct is fits (whole fits).facts.2.2 b, m.trans m'⟩

omit [NoCopies q] in
/-- Both runs look up the names of the structs that need no destruction. -/
theorem Sim.trivially {α β : Type} {f : Machine → EvalM α} {y : Nat → Machine → EvalM β} {x : EvalM α} {z : Nat → EvalM β} {Q : Post α β}
    (left : ∀ m : Machine, m.trivial = t → f m = x) (right : ∀ N (m : Machine), m.trivial = T → y N m = z N) (sim : Sim t T x z s S Q) :
    Sim t T (do f (← get)) (fun N => do y N (← get)) s S Q := fun d => by
  obtain ⟨K, sim⟩ := sim d
  refine ⟨K, ?_⟩
  have run {α : Type} (f : Machine → EvalM α) (m : Machine) : (do f (← get)).solo m = (f m).solo m := by rw [runReadBind]; rfl
  rw [run, left _ rfl]
  generalize x.solo (s.at t d) = p at sim ⊢
  cases sim with
  | fuel => exact .fuel
  | stuck h => exact .stuck fun N D hN hD => by rw [run, right _ _ rfl]; exact h N D hN hD
  | ok g q h => exact .ok g q fun N D hN hD => by rw [run, right _ _ rfl]; exact h N D hN hD
  | returned _ q => cases q
  | hard k h => exact .hard k fun N D hN hD => by rw [run, right _ _ rfl]; exact h N D hN hD

/-- The fields of a new struct in both runs. -/
theorem fieldwiseStep {n : Nat} (O : OperandOk q n) (M : ∀ m < n, MadeOk q m) {c : Name} {sd Sd : StructDecl} (name : sd.name = c)
    (name' : Sd.name = c) (same : Sd.fields = sd.fields) {args : List Expr} {ls : List (Option Late)} {p : Parts}
    (k : fields q h sd.fields args = some (h', ls)) (parts : fieldParts (partsOf q q.structs.length) c sd.fields = some p)
    (k' : loads ls h' = some h'') (g : Good s S) (sc : Scope s.store S.store h env) {de : Value → EvalM Unit} {de' : Nat → Value → EvalM Unit}
    {get : GetterCall} {get' : Nat → GetterCall} [NoCopies (stripProgram q)] :
    Sim t T (fieldwiseValue q env sd (fieldOperand c (evalOperand q n env)) (fun _ => loadOperand q n env) de args get [])
      (fun N => fieldwiseValue (stripProgram q) env Sd (fieldOperand c (evalOperand (stripProgram q) N env)) (fun _ => loadOperand (stripProgram q) N env) (de' N)
        (stripExprs args) (get' N) []) s S
      fun v v' s' S' => v = v' ∧ isStruct v = true ∧ Fits p v ∧ Moves h h'' env s.store S.store s'.store S'.store := by
  unfold fieldwiseValue operandsReleasing
  refine (fieldsStep O M args [] [] k parts g sc).bind fun os Os s' S' g ⟨xs, Xs, e, e', b, m⟩ => ?_
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at e e'
  subst e e'
  refine Sim.trivially (fun m e => by rw [e]) (fun N m e => by rw [e]) ?_
  have two (prog : Program) (t : Thunk (List Name)) (o : Operand) (f : Name × Ty) (r : o.rank = 2) (is : f.2 = .int ∨ f.2 = .bool ∨ ∃ v, o = .val v) :
      fieldRank prog t c o f.2 = 2 := by
    have first : fieldRank prog t c o f.2 = if copiedField prog t f.2 then o.copyRank else o.rank := by
      unfold fieldRank
      cases o <;> first | (cases r; done) | (simp only [Bool.and_false, Bool.false_eq_true, ite_false])
    rw [first]
    rcases is with e | e | ⟨v, rfl⟩
    · rw [e]; exact r
    · rw [e]; exact r
    · split <;> rfl
  rw [same, name, name']
  refine (simFields (fun _ _ => rfl) (fun _ _ => rfl) (two q t) (two (stripProgram q) T) g m.scope b k' n).bind
    fun vs Vs s'' S'' g₁ ⟨e, fits, e', f⟩ => ?_
  subst e e'
  exact .pure g₁ ⟨rfl, rfl, fits, m.trans f.moves⟩

omit [NoCopies q] in
/-- What the construction of a struct without an initializer does. -/
theorem evalCall_make {c : Name} {args : List Expr} {sd : StructDecl} (hash : c.startsWith "#" = false)
    (same : sd.name = c) (found : findStruct prog c = some sd) (init : sd.init = none) (moves : ownsInits prog false = false) (pre early post : List Place)
    (temps : tempsList args = [] ∨ post = []) (bare : ∀ a ∈ args, Uncopied a) (n : Nat) :
    ∃ hid, NoTemps hid ∧ evalCall prog (n + 1) env (.call c args) pre early post false = nested 1 (do
      let v ← fieldwiseValue prog env sd (fieldOperand c (evalOperand prog n env)) (fun _ => loadOperand prog n env) (destroy prog n) args (loadGetter prog n env) []
      dropAll prog n env pre
      Interp.finishCall (destroy prog n) (dropAll prog n env) early [] false hid [] 0 [] (Pure.pure .none) []
      dropAll prog n env post
      Pure.pure (.value v)) := by
  have struct : calleeStruct prog c = some sd := by unfold calleeStruct; simp only [hash, Bool.not_false, ite_true, found]
  have turns : (calleeTurns c).1 = [] := by unfold calleeTurns; simp only [hash, Bool.not_false, ite_true]
  have writes : Interp.writesBack prog env (.call c args) = false := by
    unfold Interp.writesBack
    simp only [struct, init, Option.any_none]
  refine ⟨callTemps (.call c args) post, callTemps_none temps, ?_⟩
  have keep : post.filter (!((callTemps (.call c args) post).filled ++ (callTemps
      (.call c args) post).shown).flatten.contains ·) = post := by
    rw [(callTemps_none temps).flat]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  have still (ev : Evaluators) (v : Value) : fieldsMoved prog n ev sd v = Pure.pure v := by
    cases v with
    | struct s fs =>
      have (fs : List (Name × Value)) : (fs.mapM fun (f, w) => do Pure.pure (f, ← moved prog n ev (sd.fields.lookup f) w)) = (Pure.pure fs : EvalM _) := by
        induction fs with
        | nil => rfl
        | cons f fs ih => rw [List.mapM_cons, ih]; simp only [moved, moves, Bool.false_eq_true, ite_false, pure_bind]
      simp only [fieldsMoved, this, pure_bind]
    | _ => rfl
  rw [evalCall]
  simp only [writes, keep, lateDrops, callEnds, struct, turns, constructWith, init, still, same, moved, moves, ite_self, Interp.finishCall, Bool.false_eq_true, ite_false,
    bind_assoc, pure_bind, bind_pure, Bool.false_and]
  rw [fieldwiseValue_evaluators (operand' := fieldOperand c (evalOperand prog n env)) ?_ fun out a _ => ?_]
  · intro a mem
    simp only [fieldOperand, (bare a mem).held, (bare a mem).evaluated, ite_self]
  · subst out
    simp only [fieldOperand, evalOperand]
    split <;> rfl

/-- A new struct in both runs. -/
theorem madeStep {n : Nat} (good : Ended.program q = true) (oks : ∀ m < n, ExprOk q m ∧ ResultOk q m ∧ OperandOk q m ∧ MadeOk q m) (I : ∀ m < n, InitOk q m) : MadeOk q (n + 1) := by
  intro env h h' c p e s S t T st st' acc parts g sc
  have run {args : List Expr} {pre early post : List Place} (acc : construct q h c args pre (early ++ post) = some h') :
      Sim t T (evalCall q n env (.call c args) pre early post false)
        (fun N => evalCall (stripProgram q) N env (.call c (stripExprs args)) [] [] [] false) s S (NewQ p h h' env s S) := by
    cases n with
    | zero => simp only [evalCall]; exact Sim.fuel
    | succ n =>
    rw [construct] at acc
    split at acc
    · cases acc
    rename_i no
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not] at no
    obtain ⟨⟨⟨⟨temps, hash⟩, -⟩, moves⟩, -⟩ := no
    obtain ⟨sd, plain, fine⟩ := structParts_plain parts
    simp only [plain, Option.bind_eq_bind, Option.bind_some] at acc
    split at acc
    rotate_left
    · rename_i fd init
      split at acc
      · cases acc
      rename_i known
      simp only [Option.bind_eq_some_iff] at acc
      obtain ⟨⟨h₁, ls, ms⟩, k₁, h₂, k₂, h₃, k₃, h₄, k₄, acc⟩ := acc
      split at acc
      · cases acc
      rename_i muts
      exact initCall good (fun m le => oks m (Nat.lt_succ_of_le le)) (I n (Nat.lt_succ_self n)) temps hash parts plain init (Option.isSome_iff_ne_none.mpr (by simpa using known)) k₁ k₂ k₃ k₄
        (by simpa using muts) acc g sc
    rename_i init
    simp only [Option.bind_eq_some_iff] at acc
    obtain ⟨⟨h₁, ls⟩, k₁, h₃, ⟨h₂, k₂, k₃⟩, k₄⟩ := acc
    rw [drops_append] at k₄
    obtain ⟨h₄, k₄, k₅⟩ := Option.bind_eq_some_iff.mp k₄
    have plain' := strip_plainStruct plain
    have : NoCopies (stripProgram q) := inferInstance
    have init' : (stripStruct sd).init = none := by simp [stripStruct, init]
    obtain ⟨hid, none, e⟩ := evalCall_make (env := env) hash (plain_name plain) (plain_found plain) init moves pre early post (.inl temps) (fields_taken k₁).1 n
    obtain ⟨hid', right⟩ := Classical.skolem.mp fun N => evalCall_make (env := env) (args := stripExprs args) hash (plain_name plain') (plain_found plain') init'
      (strip_moves moves) [] [] [] (.inr rfl) (fields_taken k₁).2 N
    refine Sim.succ ?_
    rw [e]
    simp only [fun N => (right N).2]
    refine Sim.level ?_
    refine (fieldwiseStep (oks n (Nat.lt_succ_self n)).2.2.1 (fun m hm => (oks m (Nat.lt_succ_of_lt hm)).2.2.2) (plain_name plain) (plain_name plain') rfl k₁ fine k₂ g sc).bind fun v v' s' S' g ⟨e, is, fits, m⟩ => ?_
    subst e
    refine Sim.bindLeft (ownDropAll m.scope k₃ n) fun _ st f₁ => ?_
    refine Sim.bindRight detDropNone ?_
    refine Sim.bind (finishSim (s₀ := { s' with store := st }) (S₀ := S') (f₁.good g rfl rfl).size f₁.scope (f₁.good g rfl rfl) (.refl f₁.scope) k₄
      flat_none false false none (fun N => (right N).1) .nil .nil .nil) fun _ _ s'' S'' g m' => ?_
    refine Sim.bindLeft (ownDropAll m'.scope k₅ n) fun _ st f₂ => ?_
    refine Sim.bindRight detDropNone ?_
    exact .pure (f₂.good g rfl rfl) ⟨v, rfl, rfl, is, fits, (m.trans (f₁.moves.trans m')).trans f₂.moves⟩
  obtain ⟨args, is, named, strip⟩ := made_shape acc
  refine Sim.succ ?_
  rw [strip]
  have direct (prog : Program) (n : Nat) (args : List Expr) (st : Bool) : evalResult prog (n + 1) env (.call c args) false st =
      nested 1 (evalCall prog n env (.call c args) [] [] [] false) := by simp only [evalResult, explicitBuiltinCopy, Expr.asTransfer]
  simp only [direct]
  have still := made_same acc
  rw [made.eq_def] at acc
  cases is with
  | call =>
    simp only [beq_self_eq_true, ite_true] at acc
    rw [direct]
    exact (run (early := []) acc).nested 1 1
  | @ends _ args pre early post =>
    simp only [beq_self_eq_true, ite_true] at acc
    have left : evalResult q (n + 1) env (.withDrops (.call c args) pre early post) false st =
        nested 1 (evalCall q n env (.call c args) pre early post false) := by
      have same : explicitBuiltinCopy q env (.withDrops (.call c args) pre early post) = .withDrops (.call c args) pre early post := still
      have same' : explicitBuiltinCopy q env (.call c args) = .call c args := rfl
      simp only [evalResult, same, same']
    rw [left]
    exact (run acc).nested 1 1

end MojoGrimoire.Soundness.Ended
