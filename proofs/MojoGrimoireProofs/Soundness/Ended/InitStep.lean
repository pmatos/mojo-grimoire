import MojoGrimoireProofs.Soundness.Ended.FunctionStep
import MojoGrimoireProofs.Soundness.Ended.Blank

/-!
The body of an initializer in both runs, given what holds of its blocks.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h₀ : Held} {env : Env} {q prog : Program} [NoCopies q] [NoCopies prog] {κ : Ctx}

/-- A body none of whose `return`s gives a value stays as it is in an initializer. -/
theorem initBody_bare : ∀ {b : List Stmt} (aliases : List Name), bareReturns b = true → initBody aliases b = b := by
  intro b
  induction b using bareReturns.induct with
  | case1 => intro _ _; rw [initBody]
  | case2 | case3 => intro _ k; simp [bareReturns] at k
  | case4 rest c a b iha ihb ih =>
    intro al k
    simp only [bareReturns, Bool.and_eq_true] at k
    rw [initBody, iha al k.1.1, ihb al k.1.2, ih al k.2]
  | case5 rest c body ihb ih =>
    intro al k
    simp only [bareReturns, Bool.and_eq_true] at k
    rw [initBody, ihb al k.1, ih al k.2]
  | case6 st rest h₁ h₂ h₃ h₄ ih =>
    intro al k
    rw [bareReturns.eq_def] at k
    rw [initBody.eq_def]
    cases st with
    | ret e => cases e with
      | none => simp only at k ⊢; rw [ih al k]
      | some e => exact absurd rfl (h₁ e)
    | refDecl x e => exact absurd rfl (h₂ x e)
    | ifElse c a b => exact absurd rfl (h₃ c a b)
    | whileLoop c b => exact absurd rfl (h₄ c b)
    | _ => simp only at k ⊢; rw [ih al k]

omit [NoCopies q] in
/-- A variable's cell is in the store. -/
theorem Scope.within {s S : Array Value} (sc : Scope s S h env) {x : Name} {b : Binding} (k : env.lookup x = some b) (hx : x ≠ "$frame") :
    b.ref.loc < s.size := by
  induction sc with
  | nil => cases k
  | mark m o sc ih =>
    rw [List.lookup_cons, show (x == "$frame") = false by simpa using hx] at k
    exact ih k
  | var _ _ _ _ _ hl _ _ sc ih =>
    rw [List.lookup_cons] at k
    split at k
    · cases k; exact hl.1.lt
    · exact ih k
  | lent _ _ _ _ _ _ hv sc ih =>
    rw [List.lookup_cons] at k
    split at k
    · cases k
      obtain ⟨_, _, c, _⟩ := hv
      exact (Array.getElem?_eq_some_iff.mp c).1
    · exact ih k

omit [NoCopies q] in
theorem Given.but {k l : Nat} {s S s' S' : Array Value} {ps : List Param} {ms : List Name} {as : List Arg} (g : Given q s S env k ps ms as)
    (a : GrownBut (some l) s s') (b : GrownBut (some l) S S') (lt : l < k) (no : ∀ x b, env.lookup x = some b → x ≠ "$frame" → b.ref.loc < l) :
    Given q s' S' env k ps ms as := by
  induction g with
  | nil => exact .nil
  | @struct k k' prm ps ms as arg r p one lent c _ ih =>
    have ne : l ≠ r.loc ∧ l < k' := by
      cases c with
      | place look frame e => have := no _ _ look frame; omega
      | temp _ le => omega
    obtain ⟨v, w, c₁, c₂, is, rest⟩ := lent
    have keep {s s' : Array Value} (g : GrownBut (some l) s s') (e : s[r.loc]? = some v) : s'[r.loc]? = some v := by
      rcases g _ _ e with e | ⟨no, -⟩ | ⟨me, -⟩
      · exact e
      · rw [is] at no; cases no
      · cases me; exact absurd rfl ne.1
    exact .struct one ⟨v, w, keep a c₁, keep b c₂, is, rest⟩ c (ih ne.2)
  | place c d e f _ ih => exact .place c d e f (ih lt)
  | value c d _ ih => exact .value c d (ih lt)
  | copied p i f _ ih => exact .copied p i f (ih lt)

omit [NoCopies q] in
/-- What holds of the caller when the struct that a call makes, in the cell after its cells, becomes another one. -/
theorem Moves.put {a A : Array Value} {v₀ : Value} (m : Moves h₀ h env (a.push v₀) (A.push v₀) s.store S.store) (sc : Scope a A h₀ env)
    (size : a.size = A.size) (v : Value) :
    Moves h₀ h env (a.push v) (A.push v) (s.store.set! a.size v) (S.store.set! a.size v) := by
  have put {a s : Array Value} (g : Grown (a.push v₀) s) : (∀ l, l < a.size → (s.set! a.size v)[l]? = s[l]?) ∧ (s.set! a.size v)[a.size]? = some v ∧
      Grown (a.push v) (s.set! a.size v) := by
    have lt : a.size < s.size := by have := g.size; simp at this; omega
    have old (l : Nat) (h : l < a.size) : (s.set! a.size v)[l]? = s[l]? := by rw [get_set]; simp [Nat.ne_of_lt h]
    have new : (s.set! a.size v)[a.size]? = some v := by rw [get_set]; simp [lt]
    refine ⟨old, new, fun l w e => ?_⟩
    by_cases h : l < a.size
    · have e' : (a.push v₀)[l]? = some w := by rw [push_get.1 l h]; rwa [push_get.1 l h] at e
      unfold Loose
      rw [old l h]
      exact g l w e'
    · have : l = a.size := by have := (Array.getElem?_eq_some_iff.mp e).1; simp at this; omega
      subst this
      rw [push_get.2] at e
      cases e; exact .inl new
  obtain ⟨old, new, g⟩ := put m.grown
  obtain ⟨old', new', g'⟩ := put m.grown'
  rw [← size] at old' new' g'
  have side {a s s' : Array Value} {l : Nat} (lt : l < (a.push v).size) (old : ∀ l, l < a.size → s'[l]? = s[l]?) (new : s'[a.size]? = some v)
      (k : l < (a.push v₀).size → s[l]? = (a.push v₀)[l]?) : s'[l]? = (a.push v)[l]? := by
    by_cases h : l < a.size
    · rw [old l h, k (by simp; omega), push_get.1 l h, push_get.1 l h]
    · have : l = a.size := by simp at lt; omega
      subst this
      rw [new, push_get.2]
  exact ⟨m.scope.above sc old fun l h => old' l (size ▸ h), m.less, g, g', fun l lt no => side lt old new fun lt => m.left l lt no,
    fun l lt no => side lt (fun l h => old' l (size ▸ h)) (by rw [← size]; exact new') fun lt => m.right l lt no⟩

/-- What the call of the initializer `fd` does in both runs with the fuel `n` of the explicit one: what `fin` and `fin'` do
after its body. The new struct lies in the cell after the stores `a` and `A` that the caller had before. -/
def InitOk (q : Program) (n : Nat) : Prop := ∀ {env : Env} {h₀ h : Held} {sd : StructDecl} {fd : FunDecl} {ms : List Name} {p : Parts} {v₀ : Value}
  {as : List Arg} {a A : Array Value} {s S : St} {t T : Thunk (List Name)} {fin : Result → List Arg → EvalM Unit}
  {fin' : Nat → Result → List Arg → EvalM Unit} {raised : List Arg → EvalM Unit} {raised' : Nat → List Arg → EvalM Unit}
  {Q : Value → Post Result Result}, initializer q sd fd = true → structParts q sd.name = some p → (Ended.params q fd.params.tail).isSome = true →
  Given q s.store S.store env (a.size + 1) fd.params.tail ms as → (∀ x ∈ ms, h.full x = some true) → ms.Nodup →
  Good s S → Scope a A h₀ env → a.size = A.size → isStruct v₀ = true → Fits (p.all false) v₀ →
  Moves h₀ h env (a.push v₀) (A.push v₀) s.store S.store →
  (∀ v s' S', isStruct v = true → Fits p v → Good s' S' → Moves h₀ h env (a.push v) (A.push v) s'.store S'.store →
    Given q s'.store S'.store env (a.size + 1) fd.params.tail ms as →
    Sim t T (fin (.value v) (.place ⟨a.size, []⟩ :: as)) (fun N => fin' N (.value v) (.place ⟨a.size, []⟩ :: as)) s' S'
      fun _ _ s'' S'' => Q v (.value v.narrow) (.value v.narrow) s'' S'') →
  Sim t T (callFun q n (initReturns fd) (.place ⟨a.size, []⟩ :: as) fin raised)
    (fun N => callFun (stripProgram q) N (initReturns (stripFun fd)) (.place ⟨a.size, []⟩ :: as) (fin' N) (raised' N)) s S
    fun r r' s' S' => ∃ v, Q v r r' s' S'

omit [NoCopies q] in
theorem initStep {n : Nat} (B : ∀ m < n, BlockOk q m) : InitOk q (n + 1) := by
  intro env h₀ h sd fd ms p v₀ as a A s S t T fin fin' raised raised' Q fine parts some given all nodup g sc₀ size is₀ fits₀ m last
  refine Sim.succ ?_
  obtain ⟨g₀, params⟩ := Option.isSome_iff_exists.mp some
  unfold initializer at fine
  cases e : fd.params with
  | nil => rw [e] at fine; cases fine
  | cons self ps =>
  rw [e, List.tail_cons] at params given last
  rw [e, parts] at fine
  simp only [params, Bool.and_eq_true, beq_iff_eq] at fine
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨origin, other⟩, solid⟩, conv⟩, name⟩, ty⟩, bare⟩, bare'⟩, body⟩ := fine
  have origin : fd.origin.isSome = false := by simpa using origin
  have sc := m.scope
  have low {x : Name} {b : Binding} (k : env.lookup x = Option.some b) (hx : x ≠ "$frame") : b.ref.loc < a.size := sc₀.within k hx
  have there : s.store[a.size]? = Option.some v₀ := m.grown.lent push_get.2 is₀
  have there' : S.store[a.size]? = Option.some v₀ := m.grown'.lent (by rw [size]; exact push_get.2) is₀
  have in₀ := (Array.getElem?_eq_some_iff.mp there).1
  have there₂ : S.store[(⟨a.size, []⟩ : Ref).loc]? = Option.some v₀ := there'
  have noFrame : ("self" : Name) ≠ "$frame" := by decide
  let me : Binding := ⟨⟨a.size, []⟩, self.conv == .owned, self.ty, false, self.conv⟩
  have own : me.owned = false := by simp only [me, conv]; rfl
  have isLent : lent me = true := by unfold lent; exact ty
  have isOut : me.conv = Option.some .out := by simp only [me, conv]
  have shown (r : Ref) : shownWhole self r = Pure.pure r :=
    shownWhole_plain (fun t k eq => by rw [eq] at ty; cases ty) r
  have bind (prog : Program) (N : Nat) (as : List Arg) : bindParams prog N (self :: ps) (.place ⟨a.size, []⟩ :: as) = (do
      let bound ← bindParams prog N ps as
      Pure.pure (("self", me) :: bound)) := by
    simp only [bindParams, conv, name, beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, pure_bind, shown, me]
  have params₁ : (initReturns fd).params = self :: ps := e
  have params₂ : (initReturns (stripFun fd)).params = self :: ps := e
  have body₁ : (initReturns fd).body = fd.body := initBody_bare [] bare
  have body₂ : (initReturns (stripFun fd)).body = stripBlock fd.body := initBody_bare [] bare'
  have origin₁ : (initReturns fd).origin.isSome = false := origin
  have origin₂ : (initReturns (stripFun fd)).origin.isSome = false := origin
  have ⟨⟨gather, maker⟩, constant⟩ : (isGather fd.name = false ∧ isCopyMaker fd.name = false) ∧
      isConstantMaker fd.name = false := by simpa using other
  have other₁ (as : List Arg) : (isGather fd.name || givesCopy (initReturns fd) as) = false := by
    simp [gather, givesCopy_none (fd := initReturns fd) maker]
  have other₂ (as : List Arg) : (isGather fd.name || givesCopy (initReturns (stripFun fd)) as) = false :=
    other₁ as
  have head : self = ⟨.out, "self", self.ty⟩ := by cases self; cases conv; cases name; rfl
  unfold callFun
  simp only [other₁, other₂, Bool.false_eq_true, ite_false, registerReceiver (params₁.trans (congrArg (· :: ps) head)),
    registerReceiver (params₂.trans (congrArg (· :: ps) head)), params₁, params₂, body₁, body₂, bodyProgram,
    show (initReturns fd).name = fd.name from rfl, show (initReturns (stripFun fd)).name = fd.name from rfl, constant, origin₁, origin₂, bind_assoc, pure_bind]
  refine Sim.level (Sim.releasing ?_)
  refine Sim.bind (registerOk (fd := {initReturns fd with params := ps}) given params g ⟨rfl, rfl, rfl⟩) fun xs Xs s S _ ⟨e₀, e₁, e₂, passed⟩ => ?_
  subst e₀ e₁ e₂
  replace passed : Given q s.store S.store env (a.size + 1) ps ms Xs := passed
  simp only [bind, bind_assoc, pure_bind]
  refine Sim.bind (bindOk passed params all nodup g sc) fun e E s₁ S₁ g₁ ⟨eq, b⟩ => ?_
  subst eq
  have known : ∀ l ∈ mutCells (ps.map (·.conv == .mutable)) E, l < a.size ∧ l ∈ held h env := fun l hl => by
    obtain ⟨x, hx, b', look, frame, rfl⟩ := b.muts l hl
    obtain ⟨b₀, look', -, -, -, hc, -⟩ := sc.lookup (all x hx)
    rw [look] at look'; cases look'
    exact ⟨low look frame, hc rfl⟩
  let κ : Ctx := ⟨s.store, S.store, ⟨false :: ps.map (·.conv == Conv.mutable), Option.some p⟩, frameMark.2, ("self", me) :: E,
    List.forall_mem_cons.mpr ⟨noFrame, b.named⟩, by simp [b.length], fun l hl => Nat.lt_trans (known l (by simpa [mutCells] using hl)).1 in₀, g.size,
    fun l e => by cases e; exact in₀⟩
  have cellsEq : κ.cells = mutCells (ps.map (·.conv == .mutable)) E := rfl
  have meEq : κ.me = Option.some a.size := rfl
  have inside : In κ (frameMark :: ("self", me) :: E) := by
    refine ⟨?_, ?_, ⟨[], rfl⟩, ?_, ?_, ?_⟩
    · intro l hl
      have : Ended.cells (frameMark :: ("self", me) :: E) = Ended.cells E := (cells_mark _ _).trans (cells_lent isLent _)
      rw [this] at hl
      exact b.cells l hl
    · rintro l ⟨p, hp, o, e⟩
      cases hp with
      | head => cases o
      | tail _ hp => cases hp with
        | head => rw [own] at o; cases o
        | tail _ hp => exact b.owned l ⟨p, hp, o, e⟩
    · intro p hp out
      cases hp with
      | head => cases out
      | tail _ hp => cases hp with
        | head => exact ⟨rfl, rfl⟩
        | tail _ hp => exact absurd out (b.ins p hp)
    · intro p hp frame is out same
      rw [meEq] at same
      cases hp with
      | head => exact frame rfl
      | tail _ hp => cases hp with
        | head => exact out isOut
        | tail _ hp =>
          have same : a.size = p.2.ref.loc := Option.some.inj same
          rcases b.lent p hp is with ⟨x, b', look, hx, e⟩ | le | le
          · have := low look hx; omega
          · omega
          · omega
    · refine List.pairwise_cons.mpr ⟨fun p _ k => (by cases k.1), List.pairwise_cons.mpr ⟨fun p hp k => b.ins p hp k.2,
        List.pairwise_of_forall_mem_list fun p hp _ _ k => b.ins p hp k.1⟩⟩
  have frame : Frame κ s₁.store S₁.store :=
    ⟨b.grown.but, b.grown'.but, fun l lt _ _ => b.left l lt, fun l lt _ _ => b.right l lt⟩
  have scope : Scope s₁.store S₁.store (("self", { full := false, parts := Option.some (p.all false), mine := true }) :: g₀) (("self", me) :: E) :=
    .lent noFrame rfl own isLent ⟨rfl, rfl, by rw [isOut]; rfl⟩ rfl ⟨v₀, v₀, b.grown.lent there is₀, b.grown'.lent there' is₀, is₀, rfl, fits₀⟩ b.scope
  have run : Sim t T (runBody q n false (("self", me) :: E) fd.body) (fun N => runBody (stripProgram q) N false (("self", me) :: E) (stripBlock fd.body)) s₁ S₁
      (Back κ s₁.store S₁.store) := by
    split at body
    · cases body
    · rename_i k
      exact bodyStep (κ := κ) B k (fun h' e => by cases e) g₁ scope inside frame
    · rename_i h' k
      exact bodyStep (κ := κ) B k (fun h'' e => by cases e; exact body) g₁ scope inside frame
  refine Sim.bind (Sim.releasing run.leaving) fun r r' s₂ S₂ g₂ ⟨le, w, e, e', f, same, fr⟩ => ?_
  subst e e'
  obtain ⟨_, first, v, _, cell, cell', is, get, fits⟩ := same.2 p rfl
  cases first
  cases get
  have whole : Whole q v := partsOf_whole parts fits
  have result (prog : Program) (fd' : FunDecl) (is : fd'.params = self :: ps) (st : St) (T : Thunk (List Name)) (cell : st.store[a.size]? = Option.some v) (r : Result) :
      Sure T (Interp.outResult prog fd' (("self", me) :: E) r) st (.value v) st := by
    unfold Interp.outResult
    simp only [is, List.find?_cons, conv, beq_self_eq_true, name, List.lookup_cons]
    change Sure T (liftM (readRef me.ref >>= fun w => Pure.pure (.value w) : StepM Result)) st _ st
    rw [lift_bind]
    exact (Has.readWhole ⟨v, cell, rfl⟩ whole.facts.1 true).bind .pure
  refine Sim.bindLeft (result q _ params₁ s₂ t cell _).own fun _ st ⟨e₁, e₂⟩ => ?_
  subst e₁
  cases (congrArg St.store e₂ : st = _)
  refine Sim.bindRight (b := .value v) (S' := S₂) ⟨0, fun N D _ _ => result _ _ params₂ S₂ T cell' _ D⟩ ?_
  have put := m.put sc₀ size v
  have but {b s₂ : Array Value} (g : GrownBut κ.me b s₂) (there : b[a.size]? = Option.some v₀) (cell : s₂[a.size]? = Option.some v) :
      Grown (b.set! a.size v) s₂ := fun l w e => by
    have lt := (Array.getElem?_eq_some_iff.mp there).1
    rw [get_set] at e
    split at e
    · rename_i h; cases e; rw [h.1]; exact .inl cell
    · rename_i h
      rcases g l w e with e | h | ⟨me, -⟩
      · exact .inl e
      · exact .inr h
      · cases me; exact absurd ⟨rfl, lt⟩ h
  have grown := but fr.grown there cell
  have grown' := but fr.grown' there' cell'
  have other {b : Array Value} {l : Nat} (h : l < a.size) : (b.set! a.size v)[l]? = b[l]? := by rw [get_set]; simp [Nat.ne_of_lt h]
  have rest {b s₂ : Array Value} (there : b[a.size]? = Option.some v₀) (cell : s₂[a.size]? = Option.some v) {l : Nat} (k : κ.me ≠ Option.some l → s₂[l]? = b[l]?) :
      s₂[l]? = (b.set! a.size v)[l]? := by
    have lt := (Array.getElem?_eq_some_iff.mp there).1
    rw [get_set]
    by_cases h : a.size = l
    · subst h; simp [lt, cell]
    · simp only [show ¬ l = a.size from fun e => h e.symm, false_and, ite_false]
      exact k fun e => h (Option.some.inj e)
  have m₂ : Moves h h env (s.store.set! a.size v) (S.store.set! a.size v) s₂.store S₂.store := by
    refine ⟨put.scope.keep grown grown' fun l hl => ?_, fun _ h => h, grown, grown',
      fun l lt no => rest there cell (fr.left l (by simpa using lt) fun h => no (known l h).2),
      fun l lt no => rest there' cell' (fr.right l (by simpa using lt) fun h => no (known l h).2)⟩
    by_cases mem : l ∈ κ.cells
    · exact same.1 l mem
    · obtain ⟨v, f, x, x'⟩ := put.scope.same l hl
      have lt := sc.lt l (held_sub sc l hl)
      exact ⟨v, f, (rest there cell (fr.left l lt mem)).trans x, (rest there' cell' (fr.right l (g.size ▸ lt) mem)).trans x'⟩
  have after := last v s₂ S₂ is fits g₂ (put.trans m₂) (given.but fr.grown fr.grown' (Nat.lt_succ_self _) fun _ _ => low)
  exact after.up.bind fun _ _ s₃ S₃ g₃ k => .pure g₃ ⟨v, k⟩

end MojoGrimoire.Soundness.Ended
