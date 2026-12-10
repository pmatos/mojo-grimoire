import MojoGrimoire.Soundness.ScalarStore
import MojoGrimoire.Soundness.RefPush

/-!
The frame admits shared cells. The example is a frame in which the
reference `r`, bound with `ref r = x`, shares the cell of the owned `Int`
`x`, and the two `read` parameters `a` and `b` share one cell: the
restated `ScalarFrame` holds of it, so its new conditions are not vacuous,
and writing `x` keeps it.
Two `read` parameters may share a cell where a call binds them too
(`ParamsApart`). Binding a reference with `ref r = y` keeps any frame,
whether or not `y` holds a value, as the shared proof's `ref` statements
need.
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
that the run gives it, at `y`'s cell (`ScalarFrame.pushRef`). -/
theorem pushRef {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env) {y : Name} {w : VarState} {by_ : Binding}
    (found : vars.find? (·.name == y) = some w) (plain : ScalarAccess w.access)
    (bound : env.lookup y = some by_) {v : VarState} {m : Bool}
    (fresh : vars.find? (·.name == v.name) = none) (access : v.access = .alias [.var y] m false false) :
    ScalarFrame prog store (v :: vars) ((v.name, ⟨by_.ref, false, by_.ty, true⟩) :: env) :=
  frame.pushRef bound found (by rcases plain with h | h | h <;> rw [h] <;> simp) (.var bound) fresh access

/-- Two `read` parameters may be bound to one cell. -/
theorem readParamsShare :
    ParamsApart [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩] [("a", varBinding 1 a), ("b", varBinding 1 b)] := by
  intro prm c hc prm' c' hc' _ _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with h | h <;> rcases hc' with h' | h' <;>
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h').1] <;> exact ⟨rfl, rfl⟩

end MojoGrimoireTest.Soundness.SharedFrame
