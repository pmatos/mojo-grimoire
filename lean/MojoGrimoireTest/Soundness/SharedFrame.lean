import MojoGrimoire.Soundness.ScalarStore

/-!
The frame admits shared cells. The example is a frame in which the
reference `r`, bound with `ref r = x`, shares the cell of the owned `Int`
`x`, and the two `read` parameters `a` and `b` share one cell: the
restated `ScalarFrame` holds of it, so its new conditions are not vacuous,
and writing `x` keeps it.
Two `read` parameters may share a cell where a call binds them too
(`ParamsApart`). Binding a reference with `ref r = y` keeps any frame,
whether or not `y` holds a value: the shape of the frame suits the `ref`
statements that the next step of the shared proof admits.
-/

namespace MojoGrimoireTest.Soundness.SharedFrame

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

def x : VarState := ⟨"x", .int, .owned, [], [], [[]], [], []⟩
def r : VarState := ⟨"r", .int, .alias [.var "x"] true false false, [], [], [[]], [], []⟩
def a : VarState := ⟨"a", .int, .readOnly, [], [], [[]], [], []⟩
def b : VarState := ⟨"b", .int, .readOnly, [], [], [[]], [], []⟩

def env : Env :=
  [("r", ⟨⟨0, []⟩, false, .int, true⟩), ("x", varBinding 0 x), ("a", varBinding 1 a), ("b", varBinding 1 b)]

theorem intCell (v : VarState) (n : Int) (access : ScalarAccess v.access) (ty : v.ty = .int)
    (held : v.held = [[]]) : ScalarCell v (.int n) where
  access := access
  ty := .inl (.inl ty)
  fits := .inr (.scalar (ty ▸ .int n))
  full := fun _ => .scalar (ty ▸ .int n)
  empty := fun h => by simp [held, initialized] at h
  borrowed := fun _ => ty ▸ .int n

/-- The reference `r` is the only variable of the frame bound with `ref`. -/
theorem onlyRef {y : Name} {v : VarState} {os : List Place} {m sub tmp : Bool}
    (found : [r, x, a, b].find? (·.name == y) = some v) (alias : v.access = .alias os m sub tmp) :
    v = r ∧ os = [.var "x"] := by
  rcases List.mem_cons.mp (List.mem_of_find?_eq_some found) with rfl | mem
  · simp only [r, Access.alias.injEq] at alias
    exact ⟨rfl, alias.1.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [x, a, b] at alias

theorem shared {prog : Program} (noDeinit : NoDeinit prog) :
    ScalarFrame prog #[.int 1, .int 2] [r, x, a, b] env := by
  refine ⟨.refl _, by decide, fun v mem access => ?_, fun v mem free => ?_, fun v hv w hw ne c d hc hd pc pd over => ?_,
    ⟨fun y v os m sub tmp found alias o mem => ?_, fun y v os m sub found alias => ?_⟩, ?_,
    fun e mem => ?_, noDeinit⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · simp [ScalarAccess, r] at access
    · exact ⟨0, .int 1, rfl, rfl, .inl (intCell x 1 (.inl rfl) rfl rfl)⟩
    · exact ⟨1, .int 2, rfl, rfl, .inl (intCell a 2 (.inr (.inl rfl)) rfl rfl)⟩
    · exact ⟨1, .int 2, rfl, rfl, .inl (intCell b 2 (.inr (.inl rfl)) rfl rfl)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, ⟨_, _, _, _, rfl⟩, rfl, rfl⟩
    all_goals exact absurd (by simp [ScalarAccess, x, a, b]) free
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hw
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      simp [env, varBinding, r, x, a, b, List.lookup] at hc hd ne ⊢ <;>
      (subst hc; subst hd; simp_all [Overlaps])
  · obtain ⟨rfl, rfl⟩ := onlyRef found alias
    rw [List.mem_singleton.mp mem]
    exact ⟨x, by simp [r, x, splitPlace], by simp [x]⟩
  · obtain ⟨rfl, rfl⟩ := onlyRef found alias
    have name : y = "r" := (beq_iff_eq.mp (List.find?_some (p := fun v : VarState => v.name == y) found)).symm
    subst name
    exact ⟨_, rfl, .var "x", List.mem_singleton_self _, At.var (b := varBinding 0 x) rfl⟩
  · refine .cons (fun os m sub tmp alias o mem => ?_) (PositionalRooted.start fun v mem => ?_)
    · simp only [r, Access.alias.injEq] at alias
      rw [← alias.1, List.mem_singleton] at mem
      subst mem
      exact ⟨x, by simp [x, a, b, splitPlace], by simp [x]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp [x, a, b]
  · simp only [env, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [varBinding]

/-- Writing `x` while `r` is in scope keeps the frame. -/
theorem writeShared {prog : Program} (noDeinit : NoDeinit prog) :
    ScalarFrame prog (#[.int 1, .int 2].set! 0 (.int 5)) (setVar.go x [r, x, a, b]) env :=
  (shared noDeinit).writeVar (by simp) rfl rfl rfl (by simp [x]) rfl (intCell x 5 (.inl rfl) rfl rfl)

/-- Binding `r` with `ref r = y`, to the variable `y` that is no reference,
keeps any frame, whether or not `y` holds a value: `r` gets the binding
that the run gives it, at `y`'s cell. -/
theorem pushRef {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env) {y : Name} {w : VarState} {by_ : Binding}
    (found : vars.find? (·.name == y) = some w) (plain : ScalarAccess w.access)
    (bound : env.lookup y = some by_) {v : VarState} {m : Bool}
    (fresh : vars.find? (·.name == v.name) = none) (access : v.access = .alias [.var y] m false false) :
    ScalarFrame prog store (v :: vars) ((v.name, ⟨by_.ref, false, by_.ty, true⟩) :: env) := by
  have notIn : v.name ∉ vars.map VarState.name := fun h => by
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp h
    have := List.find?_eq_none.mp fresh u hu
    simp [eq] at this
  have past : ∀ u ∈ vars, ((v.name, (⟨by_.ref, false, by_.ty, true⟩ : Binding)) :: env).lookup u.name =
      env.lookup u.name := fun u hu => lookup_cons_ne fun eq => notIn (eq ▸ List.mem_map_of_mem hu)
  have here : ((v.name, (⟨by_.ref, false, by_.ty, true⟩ : Binding)) :: env).lookup v.name =
      some ⟨by_.ref, false, by_.ty, true⟩ := by simp [List.lookup]
  have notRef : ¬ ScalarAccess v.access := fun h => by rcases h with h | h | h <;> rw [access] at h <;> cases h
  have roots : ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os,
      ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias .. := by
    intro os m sub tmp h o mem
    rw [access, Access.alias.injEq] at h
    rw [← h.1, List.mem_singleton] at mem
    subst mem
    refine ⟨w, by simpa [splitPlace] using found, ?_⟩
    rcases plain with h | h | h <;> rw [h] <;> simp
  refine ⟨.cons _ frame.names, List.nodup_cons.mpr ⟨notIn, frame.distinct⟩, fun u hu ok => ?_, fun u hu free => ?_,
    fun u hu u' hu' ne a b ha hb pa pb over => ?_,
    frame.refs.push fresh roots fun os m sub h => ?_, .cons roots frame.positional, fun e he => ?_, frame.noDeinit⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact absurd ok notRef
    · rw [past u hu]
      exact frame.cells u hu ok
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, here, ⟨_, _, _, _, access⟩, rfl, rfl⟩
    · obtain ⟨b, seen, ref⟩ := frame.refBindings u hu free
      exact ⟨b, (past u hu).trans seen, ref⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · rw [here] at ha
      cases ha
      cases pa
    rcases List.mem_cons.mp hu' with rfl | hu'
    · rw [here] at hb
      cases hb
      cases pb
    exact frame.apart u hu u' hu' ne a b ((past u hu).symm.trans ha) ((past u' hu').symm.trans hb) pa pb over
  · rw [access, Access.alias.injEq] at h
    exact ⟨.var y, by rw [← h.1]; exact List.mem_singleton_self _, At.var (b := by_) bound⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact frame.allocated (y, by_) (lookup_mem bound)
    · exact frame.allocated e he

/-- Two `read` parameters may be bound to one cell. -/
theorem readParamsShare :
    ParamsApart [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩] [("a", varBinding 1 a), ("b", varBinding 1 b)] := by
  intro prm c hc prm' c' hc' _ _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with h | h <;> rcases hc' with h' | h' <;>
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h').1] <;> exact ⟨rfl, rfl⟩

end MojoGrimoireTest.Soundness.SharedFrame
