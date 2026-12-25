import MojoGrimoireProofs.Soundness.Ended.MethodShape

/-!
A call of `append`, `pop` or `len` in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

theorem drops_append (a b : List Place) (h : Held) : drops (a ++ b) h = (drops a h).bind (drops b) := List.foldlM_append

/-- The value that `len` gives, or none when it stops the run. -/
theorem lenOf_flat (f : Flat v) : ∃ k, (∀ x, Interp.lenOf x = x >>= k) ∧ ((∃ e, Hard (.error e) ∧ k v = fail e) ∨ ∃ w, Flat w ∧ k v = Pure.pure w) := by
  refine ⟨_, fun _ => rfl, ?_⟩
  cases v <;> first | exact .inr ⟨_, flat_int, rfl⟩ | exact .inl ⟨.stuck _, trivial, rfl⟩ | (simp [Flat] at f; done)

omit [NoCopies prog] in
/-- The value of a variable, the elements of a list not checked. -/
theorem ownListArg {x : Name} {b : Binding} (at1 : At1 s.store env x b v) (n : Nat) :
    Own t (evalListArg prog n env (.place (.var x)) false) s fun w s' => w = v ∧ s' = s := by
  cases n with
  | zero => exact .fuel
  | succ n =>
    simp only [evalListArg]
    refine Own.nested 1 ((ownPlaceResult at1.look n).and fun r st e => ?_)
    obtain ⟨rfl, e⟩ := e
    cases congrArg St.store e
    exact ((detRead at1.path at1.cell at1.flat false).own).weaken fun _ _ e => e

omit [NoCopies prog] in
theorem detListArg {x : Name} {b : Binding} (at1 : At1 S.store env x b v) :
    Det T (fun n => evalListArg prog n env (.place (.var x)) false) S v S := by
  refine Det.succ ?_
  simp only [evalListArg]
  exact Det.nested 1 ((detPlaceResult at1.look).bind (detRead at1.path at1.cell at1.flat false).det)

omit [NoCopies q] in
/-- The end of a call that gave a value with no parts, and the ends after it. -/
theorem endStep {n : Nat} {early post : List Place} (g : Good s S) (sc : Scope s.store S.store h env) (k : drops (early ++ post) h = some h')
    {w : Value} (f : Flat w) (d D : Bool) {hid : CallTemps} {hid' : Nat → CallTemps} (no : NoTemps hid) (no' : ∀ N, NoTemps (hid' N))
    {u v v' : Value} (fu : Flat u) {r r' : Result} (e : r = .value v) (e' : r' = .value v') (a : Stays d v u) (a' : Stays D v' u) :
    Sim t T (do
        Interp.finishCall (destroy q n) (dropAll q n env) early [] d hid [] 0 [] (Pure.pure w) []
        dropAll q n env post
        Pure.pure r)
      (fun N => do
        Interp.finishCall (destroy (stripProgram q) N) (dropAll (stripProgram q) N env) [] [] D (hid' N) [] 0 [] (Pure.pure w) []
        dropAll (stripProgram q) N env []
        Pure.pure r') s S (DropQ d D h h' env s S) := by
  rw [drops_append] at k
  obtain ⟨h₁, k, k'⟩ := Option.bind_eq_some_iff.mp k
  refine (finishSim g.size sc g (.refl sc) k f d D no no' .nil .nil .nil).bind fun _ _ s' S' g m => ?_
  refine Sim.bindLeft (ownDropAll m.scope k' n) fun _ st fewer => ?_
  refine Sim.bindRight detDropNone ?_
  exact .pure (fewer.good g rfl rfl) ⟨v, v', u, e, e', a, a', fu, m.trans fewer.moves⟩

omit [NoCopies q] in
/-- `len` of a variable in both runs. -/
theorem lenStep {n : Nat} (plain : plainCallee q "len" = true) (k : findFun q "len" = none) {args : List Expr} {pre early post : List Place}
    (temps : tempsList args = []) (d D : Bool) (acc : (lenOf h args >>= drops (pre ++ (early ++ post))) = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalCall q (n + 1) env (.call "len" args) pre early post d)
      (fun N => evalCall (stripProgram q) (N + 1) env (.call "len" (stripExprs args)) [] [] [] D) s S (DropQ d D h h' env s S) := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
  obtain ⟨h₁, k₁, acc⟩ := acc
  unfold lenOf at k₁
  split at k₁
  · rename_i x
    obtain ⟨rfl, full⟩ := read_some k₁
    rw [drops_append] at acc
    obtain ⟨h₂, k₂, k₃⟩ := Option.bind_eq_some_iff.mp acc
    have same : stripExprs [.place (.var x)] = [.place (.var x)] := by simp [stripExprs, stripExpr, stripPlace]
    rw [same]
    obtain ⟨hid, no, e⟩ := evalCall_len (env := env) plain pre early post (.inl temps) k d n
    obtain ⟨hid', right⟩ := Classical.skolem.mp fun N => evalCall_len (env := env) (a := .place (.var x)) (strip_plain plain) [] [] [] (.inr rfl)
      (by rw [strip_findFun, k]; rfl) D N
    rw [e]
    simp only [fun N => (right N).2]
    refine Sim.level ?_
    obtain ⟨b, v, at1, cell⟩ := sc.at1 full
    obtain ⟨c, e, res⟩ := lenOf_flat at1.flat
    simp only [e, bind_assoc]
    refine Sim.bindLeft (ownListArg ⟨at1.look, at1.path, at1.kept, cell⟩ n) fun w st ⟨e, e'⟩ => ?_
    subst e
    cases congrArg St.store e'
    refine Sim.bindRight (detListArg at1) ?_
    rcases res with ⟨e, hard, res⟩ | ⟨u, fu, res⟩
    · rw [res]
      exact .throwHard g hard
    · rw [res]
      simp only [pure_bind]
      refine Sim.bindLeft (ownDropAll sc k₂ n) fun _ st fewer => ?_
      refine Sim.bindRight detDropNone ?_
      refine (endStep (fewer.good g rfl rfl) fewer.scope k₃ flat_none d D no (fun N => (right N).1) fu rfl rfl (.dropped fu) (.dropped fu)).weaken
        fun r r' s' S' _ ⟨v, v', w, e, e', a, a', f, m⟩ => ?_
      exact ⟨v, v', w, e, e', a, a', f, fewer.moves.trans m⟩
  · cases k₁

/-- What a method of a list reads of an argument. -/
def sideIs (a : Side × Option Value) (w : Value) : Prop := a = ((none, w), none)

theorem sides_values {as : List (Side × Option Value)} {ws : List Value} (e : Each sideIs as ws) :
    as.filterMap (·.2) = [] ∧ (as.map (·.1)).map (·.2) = ws := by
  induction e with
  | nil => exact ⟨rfl, rfl⟩
  | cons e _ ih => cases e; exact ⟨by simpa using ih.1, by simpa using ih.2⟩

/-- How a method of a list reads an argument that is no getter. -/
theorem side_eq {load : Operand → EvalM Value} {getter : GetterCall} {o : Operand} (no : ∀ a b c d e, o ≠ .getter a b c d e) :
    argSide load getter o = (do Pure.pure ((none, ← readOwn load o), none)) := by
  unfold argSide loadResult readOwn
  cases o with
  | getter a b c d e => exact absurd rfl (no a b c d e)
  | _ => simp only [pure_bind, bind_assoc, map_eq_pure_bind]

omit [NoCopies q] in
/-- A program without move initializers has none without its ends. -/
theorem strip_moves (no : ownsInits q false = false) : ownsInits (stripProgram q) false = false := by
  simp only [ownsInits, declaresInit, stripProgram, List.any_map, List.any_eq_false, Function.comp_apply, Bool.false_eq_true, ite_false] at no ⊢
  intro sd hsd
  have none := no sd hsd
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, StructDecl.moveInit,
    List.find?_eq_none] at none
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, StructDecl.moveInit,
    List.find?_eq_none, stripStruct, List.mem_map]
  rintro _ ⟨fd, hfd, rfl⟩
  exact none fd hfd

omit [NoCopies q] in
/-- An operand that the check accepts is no literal of a list and no transfer, with its ends or without. -/
theorem operand_noList {e : Expr} {l : Option Late} (acc : operand q h e = some (h', l)) :
    ((∀ t es, e ≠ .list t es) ∧ ∀ p, e ≠ .transfer p) ∧ (∀ t es, stripExpr e ≠ .list t es) ∧ ∀ p, stripExpr e ≠ .transfer p := by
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

theorem Pair.noGetter {s S : Array Value} {l : Option Late} {o O : Operand} (p : Pair s S h env l o O) :
    (∀ a b c d e, o ≠ .getter a b c d e) ∧ ∀ a b c d e, O ≠ .getter a b c d e := by
  unfold Pair at p
  cases l with
  | none =>
    obtain ⟨w, -, rfl, rfl | ⟨r, rfl, -⟩⟩ := p <;> simp
  | some l =>
    obtain ⟨b, r, -, -, rfl, rfl | ⟨rfl, -⟩⟩ := p <;> simp

omit [NoCopies q] in
theorem written_length {args : List Expr} : ∀ {h h' : Held} {ls : List (Option Late)}, written q h args = some (h', ls) → ls.length = args.length := by
  induction args with
  | nil => intro h h' ls k; rw [written] at k; cases k; rfl
  | cons a args ih =>
    intro h h' ls k
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, -, ⟨h₂, ls'⟩, k₂, e⟩ := k
    cases e
    simp [ih k₂]

theorem Opers.length {α : Type} {At : α → Operand → Prop} {s S : Array Value} {ls : List (Option Late)} {xs Xs : List α}
    (o : Opers At s S h env ls xs Xs) : xs.length = ls.length := by
  induction o with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

/-- An argument of a method of a list, with its operand. -/
def Argued (x : Expr × Operand) (o : Operand) : Prop := x.2 = o ∧ ∀ t es, x.1 ≠ .list t es

theorem Argued.rank {m : Name} {k : Nat} (is : listMethod m k = true) {x : Expr × Operand} {o : Operand} (a : Argued x o) (r : o.rank = 2) :
    listArgRank m x.1 x.2 = 2 := by
  have : sliceOf m = none := by rcases listMethod_cases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨rfl, no⟩ := a
  obtain ⟨e, o⟩ := x
  unfold listArgRank
  rw [this]
  cases e with
  | list t es => exact absurd rfl (no t es)
  | _ => exact r

theorem argued_eq {operand : Expr → EvalM Operand} {e : Expr} (no : (∀ t es, e ≠ .list t es) ∧ ∀ p, e ≠ .transfer p) :
    (do Pure.pure (e, ← listOperand operand false e)) = (do Pure.pure ((fun o => (e, o)) (← operand e))) ∧ ∀ o, Argued (e, o) o := by
  refine ⟨?_, fun o => ⟨rfl, no.1⟩⟩
  unfold listOperand
  split
  · exact absurd rfl (no.2 _)
  · rfl

/-- `append` and `pop` change the list alike in both runs. -/
theorem changeStep {n : Nat} {x m : Name} {b : Binding} {vs : List Value} {ty ty' : Ty} (is : listMethod m vs.length = true)
    (flat : ∀ v ∈ vs, Flat v) (look : env.lookup x = some b) (full : h.full x = some true) (g : Good s S) (sc : Scope s.store S.store h env)
    {equal : Bool → Ty → Side → Side → EvalM Bool} {equal' : Nat → Bool → Ty → Side → Side → EvalM Bool} {drop : Value → EvalM Unit}
    {drop' : Nat → Value → EvalM Unit} {fuel' : Nat → Nat} {sides sides' : List Side} :
    Sim t T (listMethodRun equal drop ownMemory n ty b.ref m vs sides)
      (fun N => listMethodRun (equal' N) (drop' N) ownMemory (fuel' N) ty' b.ref m vs sides') s S (RessQ h h env s S) := by
  obtain ⟨k, e, on, off⟩ := listMethodRun_eq (equal := equal) (drop := drop) (copy := ownMemory) (fuel := n) (elem := ty) (r := b.ref) (sides := sides) is
  obtain ⟨k', right⟩ := Classical.skolem.mp fun N => listMethodRun_eq (equal := equal' N) (drop := drop' N) (copy := ownMemory) (fuel := fuel' N)
    (elem := ty') (r := b.ref) (sides := sides') is
  rw [e]
  simp only [fun N => (right N).1]
  obtain ⟨b', v, at1, cell⟩ := sc.at1 full
  cases at1.look.symm.trans look
  refine Sim.bindLeft (detRead at1.path cell at1.flat false).own fun w st ⟨e, e'⟩ => ?_
  subst e
  cases congrArg St.store e'
  refine Sim.bindRight (detRead at1.path at1.cell at1.flat false).det ?_
  by_cases list : ∃ es cap, w = .list es cap
  · obtain ⟨es, cap, rfl⟩ := list
    rw [on]
    simp only [fun N => (right N).2.1]
    rcases listMethodOn_flat is at1.flat flat with ⟨e, hard, stop⟩ | ⟨w, u, f, kept, run⟩
    · rw [stop]
      exact .throwHard g hard
    · rw [run]
      exact (simWrite g sc look full kept).bind fun _ _ s' S' g ⟨m, _, _⟩ => .pure g ⟨w, rfl, rfl, f, m⟩
  · have no : ∀ es cap, w ≠ .list es cap := fun es cap e => list ⟨es, cap, e⟩
    simp only [off w at1.flat no, fun N => (right N).2.2 w at1.flat no]
    exact Sim.stuckRight

omit [NoCopies q] in
theorem endMethod {n : Nat} {early post : List Place} (g : Good s S) (sc : Scope s.store S.store h env) (k : drops (early ++ post) h = some h')
    {w : Value} (f : Flat w) (d D : Bool) {hid : CallTemps} {hid' : Nat → CallTemps} (no : NoTemps hid) (no' : ∀ N, NoTemps (hid' N)) :
    Sim t T (do
        Interp.finishCall (destroy q (n + 1)) (dropAll q (n + 1) env) early [] d hid [] 0 [] (Pure.pure (Result.value w).owned) []
        ([] : List Value).forM (destroy q n)
        dropAll q (n + 1) env post
        Pure.pure (if (d && true) = true then .value .none else .value w))
      (fun N => do
        Interp.finishCall (destroy (stripProgram q) (N + 1)) (dropAll (stripProgram q) (N + 1) env) [] [] D (hid' N) [] 0 [] (Pure.pure (Result.value w).owned) []
        ([] : List Value).forM (destroy (stripProgram q) N)
        dropAll (stripProgram q) (N + 1) env []
        Pure.pure (if (D && true) = true then .value .none else .value w)) s S (DropQ d D h h' env s S) := by
  have none (f : Value → EvalM Unit) : ([] : List Value).forM f = Pure.pure () := rfl
  simp only [none, pure_bind]
  have same (d : Bool) : (if (d && true) = true then Result.value .none else .value w) = .value (if d then .none else w) := by cases d <;> rfl
  rw [same, same]
  exact (endStep (n := n + 1) (hid' := fun N => hid' (N - 1)) g sc k f d D no (fun N => no' _) f rfl rfl (.dropped f) (.dropped f)).up

/-- A call of `append` or `pop` in both runs. -/
theorem methodStep {n : Nat} (O : ∀ m ≤ n, OperandOk q m) {x m : Name} {args : List Expr} {pre early post : List Place}
    (d D : Bool) (acc : method q h x m args pre (early ++ post) = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalCall q (n + 1) env (.method (.var x) m args) pre early post d)
      (fun N => evalCall (stripProgram q) (N + 2) env (.method (.var x) m (stripExprs args)) [] [] [] D) s S (DropQ d D h h' env s S) := by
  obtain ⟨temps, list, is, full, moves, h₁, ls, h₂, h₃, k₁, k₂, k₃, full', k₄⟩ := method_acc acc
  cases n with
  | zero =>
    rw [evalCall_method_zero is]
    exact Sim.leftNested 1 .fuel
  | succ n =>
    obtain ⟨b, u, look, ty⟩ := sc.isList list
    have length := written_length k₁
    have is' : listMethod m (stripExprs args).length = true := by rw [strip_length]; exact is
    obtain ⟨hid, F, no, e, on, off⟩ := evalCall_method moves look ty is pre early post (.inl temps) d n
    obtain ⟨hid', right⟩ := Classical.skolem.mp fun N => evalCall_method (strip_moves moves) look ty is' [] [] [] (.inr rfl) D N
    obtain ⟨F', right⟩ := Classical.skolem.mp right
    rw [e]
    simp only [fun N => (right N).2.1]
    refine Sim.level ?_
    refine Sim.bindLeft (ownPlaceRef look n) fun r st ⟨e, e'⟩ => ?_
    subst e
    cases congrArg St.store e'
    refine Sim.bindRight (detPlaceRef look) ?_
    obtain ⟨b', v, at1, cell⟩ := sc.at1 full
    cases at1.look.symm.trans look
    simp only [bind_assoc]
    refine Sim.bindLeft (detRead at1.path cell at1.flat false).own fun w st ⟨e, e'⟩ => ?_
    subst e
    cases congrArg St.store e'
    refine Sim.bindRight (detRead at1.path at1.cell at1.flat false).det ?_
    by_cases isList : ∃ es cap, w = .list es cap
    · obtain ⟨es, cap, rfl⟩ := isList
      rw [on]
      simp only [fun N => (right N).2.2.1, listChange, bind_assoc]
      refine (operandsStep (O n (Nat.le_succ n)) (At := Argued) args k₁ (fun a _ _ _ _ _ _ acc _ =>
        ⟨⟨_, argued_eq (operand_noList acc).1⟩, _, fun N => (argued_eq (operand_noList acc).2).1, (argued_eq (operand := Pure.pure ∘ fun _ => .val .none) (operand_noList acc).2).2⟩)
        g sc).bind fun os Os s' S' g ⟨ps, mv⟩ => ?_
      have ranks := ps.ranks (rank := fun o : Expr × Operand => listArgRank m o.1 o.2) fun x o a r => a.rank is r
      simp only [loadFirst_two ranks.1, loadFirst_two ranks.2]
      refine (loadsStep (P := sideIs) (P' := sideIs) (fun a A g sc p k => ?_) ps g mv.scope k₂).bind
        fun vs Vs s'' S'' g₂ ⟨⟨ws, len, flat, e, E⟩, e', f⟩ => ?_
      · obtain ⟨rfl, -⟩ := a
        obtain ⟨rfl, -⟩ := A
        rw [side_eq p.noGetter.1]
        simp only [side_eq p.noGetter.2]
        exact (simReadOwn g sc p k n).bind fun v w s' S' g ⟨e, f, e', fewer⟩ => .pure g ⟨⟨v, f, rfl, by rw [e]; rfl⟩, e', fewer⟩
      · subst e'
        have size : listMethod m ws.length = true := by rw [len, length]; exact is
        rw [(sides_values e).1, (sides_values e).2]
        simp only [(sides_values E).1, (sides_values E).2]
        refine Sim.bindLeft (ownDropAll f.scope k₃ (n + 1)) fun _ st fewer => ?_
        refine Sim.bindRight (Det.up detDropNone) ?_
        refine ((changeStep size flat look full' (fewer.good g₂ rfl rfl) fewer.scope).releasing).bind fun r r' s₁ S₁ g₁ ⟨w, e, e', fw, mv'⟩ => ?_
        subst e e'
        exact (endMethod g₁ mv'.scope k₄ fw d D no fun N => (right N).1).weaken fun r r' s' S' _ ⟨v, v', w, e, e', a, a', f', m'⟩ =>
          ⟨v, v', w, e, e', a, a', f', ((mv.trans f.moves).trans (fewer.moves.trans mv')).trans m'⟩
    · have no : ∀ es cap, w ≠ .list es cap := fun es cap e => isList ⟨es, cap, e⟩
      simp only [off b.ref w at1.flat no, fun N => (right N).2.2.2 b.ref w at1.flat no]
      exact Sim.stuckRight

end MojoGrimoire.Soundness.Ended
