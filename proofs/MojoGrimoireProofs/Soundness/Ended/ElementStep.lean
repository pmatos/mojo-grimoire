import MojoGrimoireProofs.Soundness.Ended.Assignments

/-!
An assignment to an element of a list in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v w u : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- What is at a place that no path or the path of an element names gets another value. -/
theorem Kept.set {r : Ref} {b : Binding} (kept : Kept v) (is : Within r b) (at' : v.get r.path = some w) (new : Kept u) :
    ∃ v', v.set r.path u = some v' ∧ Kept v' := by
  rcases is.2 with e | ⟨j, e⟩
  · exact ⟨u, by rw [e]; rfl, new⟩
  · rw [e] at at' ⊢
    obtain ⟨f, n⟩ := kept
    cases v with
    | list es c =>
      simp only [Value.get] at at'
      obtain ⟨old, get, -⟩ := Option.bind_eq_some_iff.mp at'
      refine ⟨.list (es.set j u) c, by simp [Value.set, get], Flat.keptList (Flat.list.mpr ⟨(Flat.list.mp f).1.set j u, ?_⟩)⟩
      intro a mem
      rw [Storage.toList_set] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact (Flat.list.mp f).2 a old
      · exact new.1.narrow
    | _ => first | (simp [Flat] at f; done) | (simp [Value.get] at at'; done)

/-- Looking at a place. -/
theorem Has.inspect {r : Ref} (has : Has S.store r w) : Sure T (inspectRef r) S w S := by
  obtain ⟨v, cell, part⟩ := has
  intro D
  have state : (get : EvalM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold inspectRef
  rw [runReadBind, state]
  simp only [St.at, cell, part]
  rfl

/-- Writing to a place. -/
theorem sureWrite {r : Ref} {v' : Value} (cell : S.store[r.loc]? = some v) (set : v.set r.path u = some v') :
    Sure T (writeRef r u) S () { S with store := S.store.set! r.loc v' } := by
  intro D
  have state : (get : EvalM Machine).run (S.at T D) = (.ok (S.at T D), S.at T D) := rfl
  unfold writeRef
  rw [runReadBind, state]
  simp only [St.at, cell, set]
  rfl

omit [NoCopies q] in
/-- Both runs store the same value at a place. -/
theorem simStore {n : Nat} (moves : ownsInits q false = false) (g : Good s S) (sc : Scope s.store S.store h env) {x : Name} {b : Binding}
    (look : env.lookup x = some b) (k : h.full x = some true) {r : Ref} (is : Within r b) (has : Has s.store r w) (f : Flat w)
    (new : Flat u) (p p' : Place) (e e' : Expr) :
    Sim t T (putIn q n env p e u r) (fun N => putIn (stripProgram q) N env p' e' u r) s S fun _ _ s' S' =>
      Moves h h env s.store S.store s'.store S'.store := by
  obtain ⟨b', v, at1, cell⟩ := sc.at1 k
  cases at1.look.symm.trans look
  obtain ⟨v₀, cell₀, part⟩ := has
  rw [is.1] at cell₀
  cases cell₀.symm.trans cell
  have has : Has s.store r w := ⟨v, is.1 ▸ cell, part⟩
  have has' : Has S.store r w := ⟨v, is.1 ▸ at1.cell, part⟩
  obtain ⟨v', set, kept⟩ := at1.kept.set is part new.kept
  have full : w.empty = false := by cases w <;> first | rfl | (simp [Flat] at f; done)
  unfold putIn storeMoved
  simp only [moves, strip_moves moves, Bool.false_and, Bool.false_eq_true, ite_false]
  refine Sim.bindLeft has.inspect.own fun a st ⟨e, e'⟩ => ?_
  subst e
  cases (congrArg St.store e' : st = _)
  refine Sim.bindRight has'.inspect.det ?_
  have a : Stored s.store (s.store.set! r.loc v') b.ref.loc v' := by rw [is.1]; exact stored_set cell
  have a' : Stored S.store (S.store.set! r.loc v') b.ref.loc v' := by rw [is.1]; exact stored_set at1.cell
  simp only [full, Bool.false_eq_true, ite_false]
  refine Sim.bindLeft (sureWrite (is.1 ▸ cell) set).own fun _ st ⟨_, e⟩ => ?_
  cases (congrArg St.store e : st = _)
  refine Sim.bindRight (sureWrite (is.1 ▸ at1.cell) set).det ?_
  refine Sim.apart (P := fun _ st => st = { s with store := s.store.set! r.loc v' }) ((f.ownEnd n).and fun _ _ e => .pure e) (f.detEnd.bind .pure) fun _ st e => ?_
  cases (congrArg St.store e : st = _)
  exact ⟨⟨g.output, g.system, a.size.trans (g.size.trans a'.size.symm), a.plain (fun _ => kept.1.plain) g.left,
    a'.plain (fun _ => kept.1.plain) g.right⟩,
    .write sc look k kept a a'⟩

/-- An element is never assigned to itself: the program may move its elements. -/
theorem elem_self {p : Place} {i : Expr} (e : Expr) : assignsSelf (.index p i) e = false := by
  fun_induction assignsSelf (.index p i) e with
  | case1 _ _ ih => rw [ih, Bool.and_false]
  | case2 | case3 => exact Bool.and_false _
  | case4 => rfl

omit [NoCopies prog] in
/-- An assignment to an element: the index, the place, the value and the place again. -/
theorem assign_elem {n : Nat} {x : Name} {b : Binding} {i e : Expr} {t : Ty} (look : env.lookup x = some b) (al : b.alias = false)
    (ty : b.ty = .list t) (same : ∀ p i j, locatedDrops (.index p i) j e = e) :
    (do if assignsSelf (.index (.var x) i) e = true then
          storeSelf prog n (evaluators prog n env) (← placeRef prog n env (.index (.var x) i))
        else
          assignTo prog env (placeRef prog n env) (evalOperand prog n env) (loadOperand prog n env) (evalExpr prog n env)
            (evalExpr prog n env · true) (loadGetter prog n env)
            (storeMoved prog n (evaluators prog n env) env (.index (.var x) i) e) (.index (.var x) i) e
        Pure.pure env : EvalM Env) = (do
      let v ← evalExpr prog n env i
      let k ← asInt v
      let _ ← placeRef prog n env (.index (.var x) (.int k))
      let v ← evalExpr prog n env e true
      let r ← placeRef prog n env (.index (.var x) (.int k))
      putIn prog n env (.index (.var x) i) e v r
      Pure.pure env) := by
  unfold assignTo putIn
  have none : Interp.intElem prog env (.index (.var x) i) = none := by simp [Interp.intElem, Interp.placeTy, look, ty, Ty.isNum]
  simp only [elem_self, splitPlace, look, Option.any_some, al, Bool.false_eq_true, ite_false, none, fixIndices, same,
    pure_bind, bind_assoc]

theorem Bare.drops {e : Expr} (b : Bare e) {p : Place} {j : Place} : locatedDrops p j e = e := by cases b <;> rfl

omit [NoCopies q] in
/-- The places that end around an accepted call are variables. -/
theorem calls_vars {a : Expr} {pre post : List Place} (acc : calls q h a pre post = some h') :
    (∀ p ∈ pre, ∃ x, p = .var x) ∧ ∀ p ∈ post, ∃ x, p = .var x := by
  have both {g g' : Held} (k : drops (pre ++ post) g = some g') : (∀ p ∈ pre, ∃ x, p = .var x) ∧ ∀ p ∈ post, ∃ x, p = .var x :=
    ⟨fun p m => drops_vars k p (List.mem_append_left _ m), fun p m => drops_vars k p (List.mem_append_right _ m)⟩
  unfold calls at acc
  split at acc
  · rw [call] at acc
    split at acc
    · cases acc
    split at acc
    · split at acc
      · obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.mp acc
        exact both k
      · split at acc
        · cases acc
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
          obtain ⟨_, -, _, -, k⟩ := acc
          exact both k
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
      obtain ⟨_, -, _, -, _, -, _, k, acc⟩ := acc
      split at acc
      · cases acc
      · exact ⟨drops_vars k, drops_vars acc⟩
  · obtain ⟨-, -, -, -, -, _, _, _, _, -, -, k, -, k'⟩ := method_acc acc
    exact ⟨drops_vars k, drops_vars k'⟩
  · cases acc

omit [NoCopies q] in
/-- The places that end around an accepted expression are variables. -/
theorem ends_vars {a : Expr} {pre early post : List Place} (acc : expr q h (.withDrops a pre early post) = some h') :
    ∀ p, p ∈ pre ∨ p ∈ early ∨ p ∈ post → ∃ x, p = .var x := by
  have two {ps qs : List Place} {g₁ g₂ g₃ g₄ : Held} (k : drops ps g₁ = some g₂) (k' : drops qs g₃ = some g₄)
      (all : ∀ p, p ∈ pre ∨ p ∈ early ∨ p ∈ post → p ∈ ps ∨ p ∈ qs) : ∀ p, p ∈ pre ∨ p ∈ early ∨ p ∈ post → ∃ x, p = .var x :=
    fun p m => (all p m).elim (drops_vars k p) (drops_vars k' p)
  have one {g g' : Held} (k : drops (pre ++ early ++ post) g = some g') : ∀ p, p ∈ pre ∨ p ∈ early ∨ p ∈ post → ∃ x, p = .var x :=
    two k k fun p m => .inl (by simpa [or_assoc] using m)
  have called (is : isCall (stripExpr a) = true) : ∀ p, p ∈ pre ∨ p ∈ early ∨ p ∈ post → ∃ x, p = .var x := by
    obtain ⟨b, cb, -, ⟨rfl, -⟩ | ⟨_, _, _, e, k⟩⟩ := call_shape acc (by rwa [ends_strip])
    · cases cb
    · cases e
      obtain ⟨k, k'⟩ := calls_vars k
      intro p m
      rcases m with m | m
      · exact k p m
      · exact k' p (List.mem_append.mpr m)
  cases shape acc with
  | bare b => cases b
  | twice is =>
    obtain ⟨_, -, k⟩ := place_twice is acc
    exact one k
  | ends b =>
    cases b with
    | place =>
      obtain ⟨_, _, _, -, -, k, -, k', -⟩ := place_ends acc
      exact two k k' fun p m => by simpa using m
    | call | method => exact called (by simp [stripExpr, isCall])
    | @binary op a b =>
      rw [expr] at acc
      split at acc
      · obtain ⟨_, _, _, _, -, -, k, -⟩ := logic_acc acc
        exact two k k fun p m => .inl (by simp only [List.mem_append]; rcases m with m | m | m <;> simp [m])
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at acc
        obtain ⟨_, -, _, -, acc⟩ := acc
        split at acc
        · cases acc
        · obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.mp acc
          exact one k
    | _ =>
      rw [expr] at acc
      · obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.mp acc
        exact one k
      all_goals nofun

omit [NoCopies q] in
/-- No place that ends in an accepted expression is an element. -/
theorem same_drops {e : Expr} (k : expr q h e = some h') (p : Place) (i : Expr) (j : Place) : locatedDrops (.index p i) j e = e := by
  have keep {ps : List Place} (all : ∀ p ∈ ps, ∃ x, p = Place.var x) : (ps.map fun r => if r == .index p i then j else r) = ps := by
    refine (List.map_congr_left fun r m => ?_).trans (List.map_id ps)
    obtain ⟨x, rfl⟩ := all r m
    rfl
  have around {a : Expr} {pre early post : List Place} (k : expr q h (.withDrops a pre early post) = some h')
      (inner : locatedDrops (.index p i) j a = a) : locatedDrops (.index p i) j (.withDrops a pre early post) = .withDrops a pre early post := by
    have vars := ends_vars k
    rw [locatedDrops, inner, keep fun p m => vars p (.inl m), keep fun p m => vars p (.inr (.inl m)), keep fun p m => vars p (.inr (.inr m))]
  cases shape k with
  | bare b => exact b.drops
  | ends b => exact around k b.drops
  | twice is =>
    obtain ⟨_, k', -⟩ := place_twice is k
    refine around k ?_
    have vars := ends_vars k'
    rw [locatedDrops, (Bare.place is).drops, keep fun p m => vars p (.inl m), keep fun p m => vars p (.inr (.inl m)), keep fun p m => vars p (.inr (.inr m))]

omit [NoCopies q] in
theorem value_drops {e : Expr} (k : value q h e = some h') (p : Place) (i : Expr) (j : Place) : locatedDrops (.index p i) j e = e := by
  rcases value_acc k with k | ⟨a, pre, early, post, g, rfl, k, k'⟩
  · exact same_drops k p i j
  · have keep {ps : List Place} (all : ∀ p ∈ ps, p ∈ pre ++ early ++ post) : (ps.map fun r => if r == .index p i then j else r) = ps := by
      refine (List.map_congr_left fun r m => ?_).trans (List.map_id ps)
      obtain ⟨x, rfl⟩ := drops_vars k' r (all r m)
      rfl
    rw [locatedDrops, same_drops k, keep fun p m => by simp [m], keep fun p m => by simp [m], keep fun p m => by simp [m]]

omit [NoCopies q] in
/-- Both runs find the element again. -/
theorem simElem {n : Nat} {x : Name} (k : h.full x = some true) (i : Int)
    (E : ∀ m ≤ n, ExprOk q m) (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (placeRef q n env (.index (.var x) (.int i))) (fun N => placeRef (stripProgram q) N env (.index (.var x) (.int i))) s S
      fun r r' s' S' => r = r' ∧ ∃ b w, env.lookup x = some b ∧ Within r b ∧ Has s'.store r w ∧ Flat w ∧
        Moves h h env s.store S.store s'.store S'.store := by
  cases n with
  | zero => exact Sim.fuel
  | succ n =>
    obtain ⟨b, _, at1, -⟩ := sc.at1 k
    refine Sim.succ ?_
    simp only [placeRef, placePart, bind_assoc]
    refine Sim.nested 1 1 ?_
    refine Sim.bindLeft (ownPlaceResult at1.look n) fun a st ⟨e, e'⟩ => ?_
    rw [e', e]
    refine Sim.bindRight (detPlaceResult at1.look) ?_
    have int : expr q h (.int i) = some h := by rw [expr]
    have here := E n (Nat.le_succ n) (t := t) (T := T) false false int g sc
    rw [stripExpr] at here
    refine here.bind fun i j s' S' good ⟨e, _, m⟩ => ?_
    subst e
    refine Sim.bind (Q := fun k k' s'' S'' => k = k' ∧ s'' = s' ∧ S'' = S')
      (.still good (still_asInt i) fun _ _ _ => ⟨rfl, rfl, rfl⟩) fun j j' s'' S'' good ⟨e, e₁, e₂⟩ => ?_
    subst e e₁ e₂
    obtain ⟨b', v, at1', cell⟩ := m.scope.at1 k
    cases at1'.look.symm.trans at1.look
    refine (simIndexed good at1'.path at1'.kept cell at1'.cell _).bind fun a A s' S' g' ⟨⟨r, w, e, e', wi, get, fl⟩, e₁, e₂⟩ => ?_
    subst e e' e₁ e₂
    exact .pure g' ⟨rfl, b, w, at1.look, wi, ⟨v, wi.1 ▸ cell, get⟩, fl, m⟩

omit [NoCopies q] in
/-- The check knows whether a list holds a value. -/
theorem list_full {s S : Array Value} (sc : Scope s S h env) {x : Name} (k : h.list x = true) : ∃ c, h.full x = some c := by
  induction sc with
  | nil => simp [Held.list] at k
  | mark _ _ _ ih => exact ih k
  | @var h env y c b _ _ _ _ hw _ _ _ _ ih =>
    rw [list_cons] at k
    rw [full_cons, hw.1]
    split
    · exact ⟨_, rfl⟩
    · rename_i no
      rw [ite_eq_right no] at k
      exact ih k
  | @lent h env y c t b _ _ _ _ hc _ _ _ ih =>
    rw [list_cons, hc.2.1] at k
    rw [full_cons]
    split at k
    · cases k
    · rename_i no
      rw [ite_eq_right no]
      exact ih k

omit [NoCopies q] in
/-- The statement `xs[i] = e`. -/
theorem elementStep {n : Nat} (E : ∀ m ≤ n, ExprOk q m) (moves : ownsInits q false = false) {x : Name} {i e : Expr}
    (list : h.list x = true)
    (k : (expr q h i >>= read x >>= fun h => value q h e >>= read x) = some h') (g : Good s S) (sc : Scope s.store S.store h env)
    (inn : In κ env) (f : Frame κ s.store S.store) :
    Sim t T (execStmt q (n + 1) false env (.assign (.index (.var x) i) e)) (fun N => execStmt (stripProgram q) (N + 1) false env
      (.assign (.index (.var x) (stripExpr i)) (stripExpr e))) s S (Left κ (some h') env s.store S.store) (Back κ s.store S.store) := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨_, ⟨g₁, ki, r₁⟩, g₂, ke, r₂⟩ := k
  obtain ⟨rfl, full⟩ := read_some r₁
  obtain ⟨rfl, full'⟩ := read_some r₂
  obtain ⟨b, u, look, ty⟩ := sc.isList list
  obtain ⟨b', look', -, al, -⟩ := sc.lookup (list_full sc list).choose_spec
  cases look'.symm.trans look
  have unmade : ∀ i e, (Stmt.assign (.index (.var x) i) e).unmade? = none := fun _ _ => by simp [Stmt.unmade?]
  have right : ∀ p i j, locatedDrops (.index p i) j (stripExpr e) = stripExpr e := fun _ _ _ => (value_bare ke).drops
  simp only [execStmt, unmade, assign_elem look al ty (value_drops ke), assign_elem look al ty right]
  have here : ExprOk q n := E n (Nat.le_refl _)
  refine Sim.level (Sim.noReturn ?_)
  refine (here false false ki g sc).bind fun v v' s₁ S₁ g₁ ⟨e, _, m₁⟩ => ?_
  subst e
  refine Sim.bind (Q := fun k k' s'' S'' => k = k' ∧ s'' = s₁ ∧ S'' = S₁)
    (.still g₁ (still_asInt v) fun _ _ _ => ⟨rfl, rfl, rfl⟩) fun j j' s'' S'' g₁ ⟨e, e₁, e₂⟩ => ?_
  subst e e₁ e₂
  refine (simElem full j E g₁ m₁.scope).bind fun _ _ s₂ S₂ g₂ ⟨_, _, _, _, _, _, _, m₂⟩ => ?_
  refine (valueStep E ke g₂ m₂.scope).bind fun u u' s₃ S₃ g₃ ⟨e, fu, m₃⟩ => ?_
  subst e
  refine (simElem full' j E g₃ m₃.scope).bind fun r r' s₄ S₄ g₄ ⟨e, b₁, w, look₁, wi, has, fw, m₄⟩ => ?_
  subst e
  refine (simStore moves g₄ m₄.scope look₁ full' wi has fw fu _ _ _ _).bind fun _ _ s₅ S₅ g₅ m₅ => ?_
  exact .pure g₅ ((((m₁.trans m₂).trans m₃).trans m₄).trans m₅ |>.ended sc inn f)

end MojoGrimoire.Soundness.Ended
