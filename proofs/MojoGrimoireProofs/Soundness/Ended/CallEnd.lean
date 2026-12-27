import MojoGrimoireProofs.Soundness.Ended.Declarations
import MojoGrimoireProofs.Soundness.Ended.Whole

/-!
The end of a call: a call that the check accepts has no temporaries of its own
and writes nothing back.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog]

/-- No argument of the call fills a hidden variable. -/
def NoTemps (hid : CallTemps) : Prop := (∀ l ∈ hid.filled, l = []) ∧ ∀ l ∈ hid.shown, l = []

theorem tempsIn_none {args : List Expr} (none : tempsList args = []) : ∀ a ∈ args, tempsIn a = [] := by
  induction args with
  | nil => simp
  | cons a args ih =>
    rw [tempsList, List.append_eq_nil_iff] at none
    intro b hb
    cases hb with
    | head => exact none.1
    | tail _ hb => exact ih none.2 b hb

mutual
/-- The other run fills no hidden variable: `stripExpr` erases them. -/
theorem tempsIn_strip : ∀ e : Expr, tempsIn (stripExpr e) = []
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => by simp only [stripExpr, tempsIn]
  | .place p | .transfer p | .copy p => by simp only [stripExpr, tempsIn, rootTemps_strip p]
  | .call _ args | .list _ args | .listInit _ args => by simp only [stripExpr, tempsIn, tempsList_strip args]
  | .method p _ args => by simp only [stripExpr, tempsIn, rootTemps_strip p, tempsList_strip args, List.append_nil]
  | .unary _ a => by simp only [stripExpr, tempsIn, tempsIn_strip a]
  | .binary _ a b => by simp only [stripExpr, tempsIn, tempsIn_strip a, tempsIn_strip b, List.append_nil]
  | .callValue _ c args => by simp only [stripExpr, tempsIn, tempsIn_strip c, tempsList_strip args, List.append_nil]
  | .withDrops e _ _ _ | .temp _ e => by simp only [stripExpr, tempsIn_strip e]

@[inherit_doc tempsIn_strip]
theorem rootTemps_strip : ∀ p : Place, rootTemps (stripPlace p) = []
  | .var _ => by simp only [stripPlace, rootTemps]
  | .deref _ e => by simp only [stripPlace, rootTemps, tempsIn_strip e]
  | .field p _ | .index p _ | .transferred p => by simp only [stripPlace, rootTemps, rootTemps_strip p]

@[inherit_doc tempsIn_strip]
theorem tempsList_strip : ∀ es : List Expr, tempsList (stripExprs es) = []
  | [] => by simp only [stripExprs, tempsList]
  | e :: es => by simp only [stripExprs, tempsList, tempsIn_strip e, tempsList_strip es, List.append_nil]
end

theorem callTemps_none {f : Name} {args : List Expr} {post : List Place} (none : tempsList args = [] ∨ post = []) :
    NoTemps (callTemps (.call f args) post) := by
  unfold callTemps
  simp only
  split
  · exact ⟨by simp, by simp⟩
  · rename_i some
    have none : tempsList args = [] := none.resolve_right fun e => some (by rw [e]; rfl)
    refine ⟨?_, ?_⟩ <;>
    · intro l hl
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      rw [tempsIn_none none a ha]
      simp [fillOrder]

theorem NoTemps.flat {hid : CallTemps} (no : NoTemps hid) : (hid.filled ++ hid.shown).flatten = [] := by
  rw [List.flatten_eq_nil_iff]
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact no.1 l hl
  · exact no.2 l hl

/-- Whether an argument needs no temporary of its call. -/
def Settled (p : Pending) : Prop := (∀ r, p ≠ .arg (.temp r)) ∧ (∀ o r, p ≠ .temp o r) ∧ ∀ o x r, p ≠ .literal o x r

/-- The pending argument `p` becomes the argument `a`: the cell of a new struct, which dies with the call, or
something that the call doesn't destroy. -/
def Goes (p : Pending) (a : Arg) : Prop :=
  (∃ r, p = .arg (.temp r) ∧ a = .temp r) ∨ Settled p ∧ (∀ r, a ≠ .temp r) ∧ ∀ r b m, a ≠ .tempWith r b m

theorem Yields.goes {S : Array Value} {p : Pending} {a : Arg} (y : Yields S p a) : Goes p a := by
  rcases y with ⟨rfl, ⟨r, rfl⟩ | ⟨r, rfl⟩⟩ | ⟨own, o, v, w, rfl, -⟩
  · exact .inr (by simp [Settled])
  · exact .inl ⟨r, rfl, rfl⟩
  · refine .inr ⟨?_, by simp, by simp⟩
    cases own
    · rcases w with rfl | ⟨w, rfl, -⟩ <;> simp [Settled]
    · cases w; simp [Settled]

/-- The cell that an argument was made in. -/
def madeRef : Arg → Option Ref
  | .temp r => some r
  | _ => none

/-- The cells made for the arguments of a call. -/
def news (as : List Arg) : List Ref := as.filterMap madeRef

theorem range_news : ∀ {as : List Arg} {n : Nat}, as.length ≤ n → (List.range n).filterMap (fun j => as[j]?.bind madeRef) = news as
  | [], n, _ => by simp [news]
  | a :: as, 0, le => by simp at le
  | a :: as, n + 1, le => by
    rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    have rest := range_news (as := as) (n := n) (by simpa using le)
    have same : ((fun j => (a :: as)[j]?.bind madeRef) ∘ Nat.succ) = fun j => as[j]?.bind madeRef := by funext j; simp
    rw [same, rest]
    simp only [List.getElem?_cons_zero, Option.bind_some, news, List.filterMap_cons]

theorem Each.at {α β : Type} {G : α → β → Prop} {xs : List α} {ys : List β} (e : Each G xs ys) (j : Nat) :
    (xs[j]? = none ∧ ys[j]? = none) ∨ ∃ x y, xs[j]? = some x ∧ ys[j]? = some y ∧ G x y := by
  induction e generalizing j with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons g _ ih =>
    cases j with
    | zero => exact .inr ⟨_, _, rfl, rfl, g⟩
    | succ j => simpa using ih j

theorem Each.length {α β : Type} {G : α → β → Prop} {xs : List α} {ys : List β} (e : Each G xs ys) : xs.length = ys.length := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem forM_filterMap {α β : Type} (F : α → EvalM Unit) (f : α → Option β) (G : β → EvalM Unit) :
    ∀ {xs : List α}, (∀ x ∈ xs, F x = (f x).elim (Pure.pure ()) G) → xs.forM F = (xs.filterMap f).forM G
  | [], _ => rfl
  | x :: xs, all => by
    have rest := forM_filterMap F f G fun x hx => all x (.tail _ hx)
    rw [forM_first, all x (.head _), rest, List.filterMap_cons]
    cases f x <;> rfl

theorem flatMap_toList {α β : Type} (f : α → Option β) : ∀ xs : List α, (xs.flatMap fun x => (f x).toList) = xs.filterMap f
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.filterMap_cons, flatMap_toList f xs]
    cases f x <;> rfl

/-- What a call destroys of what it made: the cells of its new structs, the last first. -/
theorem dropMade_news {destroy : Value → EvalM Unit} {drop : Place → EvalM Unit} {hid : CallTemps} (no : NoTemps hid) {ps : List Pending}
    {as : List Arg} (goes : Each Goes ps as) :
    dropMade destroy drop as (madeBy 0 hid ps []) = (news as).reverse.forM fun r => destroyRef r destroy := by
  have get {ls : List (List Place)} (no : ∀ l ∈ ls, l = []) (j : Nat) : ls[j]?.getD [] = [] := by
    cases e : ls[j]? with
    | none => rfl
    | some l => exact no l (List.mem_of_getElem? e)
  have second (js : List Nat) : (js.flatMap fun j => (hid.shown[j]?.getD []).map Made.hidden ++
      if ps[j]? matches some (.temp ..) | some (.literal _ none _) then [Made.arg (j + 0)] else []) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun j _ => ?_
    rw [get no.2, List.map_nil, List.nil_append]
    rcases goes.at j with ⟨e, -⟩ | ⟨p, a, e, -, g⟩
    · rw [e]; rfl
    · rw [e]
      rcases g with ⟨r, rfl, -⟩ | ⟨s, -⟩
      · rfl
      · split
        · rename_i m; cases m; exact absurd rfl (s.2.1 _ _)
        · rename_i m; cases m; exact absurd rfl (s.2.2 _ _ _)
        · rfl
  have first (j : Nat) : (hid.filled[j]?.getD []).map Made.hidden ++ (if ps[j]? matches some (.arg (.temp _)) then [Made.arg (j + 0)] else []) =
      ((as[j]?.bind madeRef).map fun _ => Made.arg j).toList := by
    rw [get no.1, List.map_nil, List.nil_append]
    rcases goes.at j with ⟨e, e'⟩ | ⟨p, a, e, e', g⟩
    · rw [e, e']; rfl
    · rw [e, e']
      rcases g with ⟨r, rfl, rfl⟩ | ⟨s, no, -⟩
      · rfl
      · have none : madeRef a = none := by cases a <;> first | rfl | exact absurd rfl (no _)
        simp only [Option.bind_some, none, Option.map_none, Option.toList_none]
        split
        · rename_i m; cases m; exact absurd rfl (s.1 _)
        · rfl
  have made : madeBy 0 hid ps [] = (List.range (max hid.filled.length ps.length)).filterMap
      fun j => (as[j]?.bind madeRef).map fun _ => Made.arg j := by
    unfold madeBy
    have both := congr (congrArg (· ++ ·) (congrArg (List.flatMap · (List.range (max hid.filled.length ps.length))) (funext first)))
      (second (inTurn [] (List.range (max hid.filled.length ps.length))))
    exact both.trans ((List.append_nil _).trans (flatMap_toList _ _))
  have back : (madeBy 0 hid ps []).filterMap (fun | .arg i => as[i]?.bind madeRef | .hidden _ => none) = news as := by
    rw [made, List.filterMap_filterMap, ← range_news (as := as) (n := max hid.filled.length ps.length) (by rw [← goes.length]; omega)]
    congr 1
    funext j
    cases e : as[j]?.bind madeRef <;> simp [e]
  unfold dropMade
  rw [← back, ← List.filterMap_reverse]
  refine forM_filterMap _ _ _ fun x hx => ?_
  rw [made, List.mem_reverse, List.mem_filterMap] at hx
  obtain ⟨j, -, e⟩ := hx
  obtain ⟨r, k, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨a, k, k'⟩ := Option.bind_eq_some_iff.mp k
  cases a <;> cases k'
  simp only [k, Option.bind_some, madeRef, Option.elim_some]

theorem writeBacks_none (destroy : Value → EvalM Unit) : ∀ {as : List Arg} (_ : ∀ a ∈ as, ∀ r b m, a ≠ .tempWith r b m),
    writeBacks destroy as = Pure.pure ()
  | [], _ => rfl
  | a :: as, no => by
    have rest := writeBacks_none destroy fun a ha => no a (.tail _ ha)
    cases a with
    | tempWith r b m => exact absurd rfl (no _ (.head _) _ _ _)
    | _ => simp only [writeBacks, rest, pure_bind]

theorem finishCall_plain {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {early late : List Place} {discard : Bool}
    {hid : CallTemps} (no : NoTemps hid) {ps : List Pending} (res : EvalM Value) {as : List Arg} (goes : Each Goes ps as) :
    Interp.finishCall destroy drop early late discard hid [] 0 ps res as = (do
      drop early
      if discard then destroy (← res)
      (news as).reverse.forM fun r => destroyRef r destroy
      drop late) := by
  have back : ∀ a ∈ as, ∀ r b m, a ≠ .tempWith r b m := by
    intro a ha
    obtain ⟨j, e⟩ := List.getElem?_of_mem ha
    rcases goes.at j with ⟨-, e'⟩ | ⟨p, a', -, e', g⟩ <;> rw [e] at e' <;> cases e'
    rcases g with ⟨r, -, rfl⟩ | g
    · simp
    · exact g.2.2
  unfold Interp.finishCall
  have turns : turnsAfter 0 [] = [] := rfl
  rw [turns]
  have same : inTurn [] as = as := rfl
  rw [same, writeBacks_none destroy back, dropMade_news no goes]
  cases discard <;> simp

omit [NoCopies q] in
theorem param_whole {prm : Param} {p : Parts} (k : Ended.param q prm = some { full := false, parts := some p }) (fits : Fits p v) :
    Whole q v := by
  rcases param_cases k with ⟨-, e⟩ | ⟨s, p', -, -, parts, e⟩ <;> cases e
  exact partsOf_whole parts fits

omit [NoCopies q] in
theorem Lent.whole {s S : Array Value} {prm : Param} {t : Parts} {r : Ref} (k : Ended.param q prm = some { full := false, parts := some t })
    (l : Lent s S t r) (path : r.path = []) :
    ∃ v, s[r.loc]? = some v ∧ S[r.loc]? = some v ∧ isStruct v = true ∧ Whole q v := by
  obtain ⟨v, w, a, b, is, get, fits⟩ := l
  rw [path] at get
  cases get
  exact ⟨_, a, b, is, param_whole k fits⟩

omit [NoCopies q] in
/-- The cells of new structs among the arguments of a call. -/
theorem Given.news {k : Nat} {s S : Array Value} {ps : List Param} {ms : List Name} {as : List Arg} (g : Given q s S env k ps ms as) :
    News q k s (Ended.news as) ∧ News q k S (Ended.news as) := by
  induction g with
  | nil => exact ⟨⟨.nil, by simp [Ended.news]⟩, .nil, by simp [Ended.news]⟩
  | @struct k k' prm ps ms as a r t p l b _ ih =>
    cases b with
    | place => exact ih
    | temp path le =>
      obtain ⟨v, a, b, is, whole⟩ := l.whole p path
      have up {st : Array Value} (cell : st[r.loc]? = some v) (n : News q (r.loc + 1) st (Ended.news as)) :
          News q k st (Ended.news (.temp r :: as)) := by
        have e : Ended.news (.temp r :: as) = r :: Ended.news as := rfl
        rw [e]
        refine ⟨List.pairwise_cons.mpr ⟨fun r' hr => ?_, n.1⟩, List.forall_mem_cons.mpr ⟨⟨path, le, v, cell, is, whole⟩, fun r' hr => ?_⟩⟩
        · have := (n.2 r' hr).2.1; omega
        · obtain ⟨p, le', rest⟩ := n.2 r' hr
          exact ⟨p, by omega, rest⟩
      exact ⟨up a ih.1, up b ih.2⟩
  | place _ _ _ _ _ ih => exact ih
  | value _ _ _ ih => exact ih
  | copied _ _ _ _ ih => exact ih

omit [NoCopies q] in
theorem News.reverse {k : Nat} {s : Array Value} {rs : List Ref} (n : News q k s rs) : News q k s rs.reverse :=
  ⟨List.pairwise_reverse.mpr (n.1.imp fun h => h.symm), fun r hr => n.2 r (List.mem_reverse.mp hr)⟩

/-- Stores that differ only in cells that the environment didn't have at first. -/
theorem Scope.above {s₀ S₀ s S s' S' : Array Value} {h : Held} (sc : Scope s S h env) :
    ∀ {h₀}, Scope s₀ S₀ h₀ env → (∀ l, l < s₀.size → s'[l]? = s[l]?) → (∀ l, l < S₀.size → S'[l]? = S[l]?) → Scope s' S' h env := by
  induction sc with
  | nil => intro _ _ _ _; exact .nil
  | mark b o _ ih =>
    intro h₀ sc₀ a b'
    cases sc₀ with
    | mark _ _ sc₀ => exact .mark b o (ih sc₀ a b')
    | var hx => exact absurd rfl hx
    | lent hx => exact absurd rfl hx
  | @var h env x c b hx hp ha ht hw hl hs hn sc ih =>
    intro h₀ sc₀ a b'
    cases sc₀ with
    | mark => exact absurd rfl hx
    | var _ _ _ _ _ hl' _ _ sc₀ =>
      have e := a _ hl'.1.lt
      have e' := b' _ hl'.2.lt
      exact .var hx hp ha ht hw ⟨by unfold Loose; rw [e]; exact hl.1, by unfold Loose; rw [e']; exact hl.2⟩
        (fun hc => by unfold Same; rw [e, e']; exact hs hc) hn (ih sc₀ a b')
    | lent _ _ _ hb => rw [hw.2] at hb; cases hb
  | @lent h env x c t b hx ha ho hb hc ht hv sc ih =>
    intro h₀ sc₀ a b'
    cases sc₀ with
    | mark => exact absurd rfl hx
    | var _ _ _ _ hw => rw [hb] at hw; cases hw.2
    | lent _ _ _ _ _ _ hv' sc₀ =>
      obtain ⟨_, _, c₁, c₂, _⟩ := hv'
      have e := a _ (Array.getElem?_eq_some_iff.mp c₁).1
      have e' := b' _ (Array.getElem?_eq_some_iff.mp c₂).1
      exact .lent hx ha ho hb hc ht (by unfold Lent; rw [e, e']; exact hv) (ih sc₀ a b')

/-- What happens to cells that the environment didn't have at first counts for nothing. -/
theorem Moves.above {s₀ S₀ s S s' S' : Array Value} (sc₀ : Scope s₀ S₀ h env) (m : Moves h h' env s₀ S₀ s S)
    (a : ∀ l, l < s₀.size → s'[l]? = s[l]?) (b : ∀ l, l < S₀.size → S'[l]? = S[l]?) : Moves h h' env s₀ S₀ s' S' where
  scope := m.scope.above sc₀ a b
  less := m.less
  grown l v e := by
    have := a l (Array.getElem?_eq_some_iff.mp e).1
    unfold Loose
    rw [this]
    exact m.grown l v e
  grown' l v e := by
    have := b l (Array.getElem?_eq_some_iff.mp e).1
    unfold Loose
    rw [this]
    exact m.grown' l v e
  left l lt hl := (a l lt).trans (m.left l lt hl)
  right l lt hl := (b l lt).trans (m.right l lt hl)

omit [NoCopies q] in
/-- The end of a call in both runs, which started in the states `s₀` and `S₀`. -/
theorem finishSim {n : Nat} {early : List Place} {s₀ S₀ : St} {h₀ : Held} (g₀ : s₀.store.size = S₀.store.size) (sc₀ : Scope s₀.store S₀.store h₀ env)
    (g : Good s S) (m : Moves h₀ h env s₀.store S₀.store s.store S.store)
    (k : drops early h = some h') {w : Value} (f : Flat w) (d D : Bool) {hid : CallTemps} {hid' : Nat → CallTemps} (no : NoTemps hid)
    (no' : ∀ N, NoTemps (hid' N)) {ps : List Param} {ms : List Name} {qs Qs : List Pending} {as : List Arg}
    (given : Given q s.store S.store env s₀.store.size ps ms as) (goes : Each Goes qs as) (goes' : Each Goes Qs as) :
    Sim t T (Interp.finishCall (destroy q n) (dropAll q n env) early [] d hid [] 0 qs (Pure.pure w) as)
      (fun N => Interp.finishCall (destroy (stripProgram q) N) (dropAll (stripProgram q) N env) [] [] D (hid' N) [] 0 Qs (Pure.pure w) as) s S
      fun _ _ s' S' => Moves h₀ h' env s₀.store S₀.store s'.store S'.store := by
  rw [finishCall_plain no _ goes]
  have right (N : Nat) := finishCall_plain (destroy := destroy (stripProgram q) N) (drop := dropAll (stripProgram q) N env) (early := [])
    (late := []) (discard := D) (no' N) (Pure.pure w) goes'
  simp only [right]
  refine Sim.bindLeft (ownDropAll m.scope k n) fun _ st fewer => ?_
  refine Sim.bindRight detDropNone ?_
  have good := fewer.good g rfl rfl
  have m := m.trans fewer.moves
  obtain ⟨news, news'⟩ := (given.grown fewer.grown .refl).news
  have last : Sim t T (do (Ended.news as).reverse.forM (fun r => destroyRef r (destroy q n)); dropAll q n env [])
      (fun N => do
        (Ended.news as).reverse.forM (fun r => destroyRef r (destroy (stripProgram q) N)); dropAll (stripProgram q) N env [])
      { s with store := st } S fun _ _ s' S' => Moves h₀ h' env s₀.store S₀.store s'.store S'.store := by
    obtain ⟨st', det, e'⟩ := detEndNews (T := T) s₀.store.size news'.reverse
    refine Sim.bindLeft (ownEndNews n s₀.store.size (s := { s with store := st }) news.reverse) fun _ st₂ e => ?_
    refine Sim.bindRight det ?_
    have m := m.above sc₀ e.below fun l lt => e'.below l (g₀ ▸ lt)
    have good : Good { s with store := st₂ } { S with store := st' } :=
      ⟨good.output, good.system, e.size.trans (good.size.trans e'.size.symm), e.plain good.left, e'.plain good.right⟩
    exact Sim.apart (ownDropAll m.scope rfl n) detDropNone fun _ _ f => ⟨f.good good rfl rfl, m.trans f.moves⟩
  have right : Sim t T (do (Ended.news as).reverse.forM (fun r => destroyRef r (destroy q n)); dropAll q n env [])
      (fun N => do
        if D then destroy (stripProgram q) N w
        (Ended.news as).reverse.forM (fun r => destroyRef r (destroy (stripProgram q) N)); dropAll (stripProgram q) N env [])
      { s with store := st } S fun _ _ s' S' => Moves h₀ h' env s₀.store S₀.store s'.store S'.store := by
    cases D with
    | false => simpa using last
    | true =>
      simp only [ite_true]
      exact Sim.bindRight (f.detDestroy (stripProgram q)) last
  cases d with
  | false => simpa using right
  | true =>
    simp only [ite_true, pure_bind] at right ⊢
    refine Sim.bindLeft (f.ownDestroy q n) fun _ st' e => ?_
    have e : st' = st := congrArg St.store e
    subst e
    exact right

end MojoGrimoire.Soundness.Ended
