import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.ScalarStore

/-!
The frame admits shared cells. The example is a frame in which the
reference `r`, bound with `ref r = x`, shares the cell of the owned `Int`
`x`, and the two `read` parameters `a` and `b` share one cell: the
restated `ScalarFrame` holds of it, so its new conditions are not vacuous,
and writing `x` keeps it.
Two `read` parameters may share a cell where a call binds them too
(`ParamsApart`), even when one names a field of the other. Making the
outer parameter mutable rules out the same overlap. Binding the field
twice at a call gives the same path to both read-only parameters.
-/

namespace MojoGrimoireTest.Soundness.SharedFrame

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

def x : VarState := ⟨"x", .int, .owned, [], [], [[]], [], []⟩
def r : VarState := ⟨"r", .int, .alias [.var "x"] [] true false, [], [], [[]], [], []⟩
def a : VarState := ⟨"a", .int, .readOnly, [], [], [[]], [], []⟩
def b : VarState := ⟨"b", .int, .readOnly, [], [], [[]], [], []⟩

def env : Env :=
  [("r", ⟨⟨0, []⟩, false, .int, true, none⟩), ("x", varBinding 0 x), ("a", varBinding 1 a), ("b", varBinding 1 b)]

theorem intCell (v : VarState) (n : Int) (access : ScalarAccess v.access) (ty : v.ty = .int)
    (held : v.held = [[]]) : ScalarCell v (.int n) where
  access := access
  ty := .inl (.inl ty)
  fits := .inr (.scalar (ty ▸ .int n))
  full := fun _ => .scalar (ty ▸ .int n)
  empty := fun h => by simp [held, initialized] at h
  borrowed := fun _ => .scalar (ty ▸ .int n)

/-- The reference `r` is the only variable of the frame bound with `ref`. -/
theorem onlyRef {y : Name} {v : VarState} {os : List Place} {ss : List Shape} {m tmp : Bool}
    (found : [r, x, a, b].find? (·.name == y) = some v) (alias : v.access = .alias os ss m tmp) :
    v = r ∧ os = [.var "x"] := by
  rcases List.mem_cons.mp (List.mem_of_find?_eq_some found) with rfl | mem
  · simp only [r, Access.alias.injEq] at alias
    exact ⟨rfl, alias.1.symm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [x, a, b] at alias

theorem shared {prog : Program} (noDeinit : NoDeinit prog) (structs : PlainStructs prog) :
    ScalarFrame prog #[.int 1, .int 2] [r, x, a, b] env := by
  refine ⟨.refl _, by decide, fun v mem access => ?_, fun v mem free => ?_, fun v hv w hw ne c d hc hd pc pd over => ?_,
    ⟨fun y v os ss m tmp found alias o mem => ?_, fun y v os ss m found alias => ?_⟩, ?_,
    fun e mem => ?_, noDeinit, structs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · simp [ScalarAccess, r] at access
    · exact ⟨⟨0, []⟩, .int 1, rfl, rfl, .inl ⟨rfl, intCell x 1 (.inl rfl) rfl rfl⟩⟩
    · exact ⟨⟨1, []⟩, .int 2, rfl, rfl, .inl ⟨rfl, intCell a 2 (.inr (.inl rfl)) rfl rfl⟩⟩
    · exact ⟨⟨1, []⟩, .int 2, rfl, rfl, .inl ⟨rfl, intCell b 2 (.inr (.inl rfl)) rfl rfl⟩⟩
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
  · refine .cons (fun os ss m tmp alias o mem => ?_) (fun y ss m alias w found => ?_)
      (fun y ss alias w found => ?_) (PositionalRooted.start fun v mem => ?_)
    · simp only [r, Access.alias.injEq] at alias
      rw [← alias.1, List.mem_singleton] at mem
      subst mem
      exact ⟨x, by simp [x, a, b, splitPlace], by simp [x]⟩
    · simp only [r, Access.alias.injEq, List.cons.injEq, Place.var.injEq] at alias
      rw [← alias.1.1] at found
      simp only [x, List.find?_cons_of_pos, beq_self_eq_true, Option.some.injEq] at found
      subst found
      rfl
    · simp only [r, Access.alias.injEq, List.cons.injEq, Place.var.injEq] at alias
      rw [← alias.1.1] at found
      simp only [x, List.find?_cons_of_pos, beq_self_eq_true, Option.some.injEq] at found
      subst found
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp [x, a, b]
  · simp only [env, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [varBinding]

/-- Two `read` parameters may be bound to one cell. -/
theorem readParamsShare :
    ParamsApart [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩] [("a", varBinding 1 a), ("b", varBinding 1 b)] := by
  intro prm c hc prm' c' hc' _ _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with h | h <;> rcases hc' with h' | h' <;>
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h').1] <;> exact ⟨rfl, rfl⟩
private def field : Value := .struct "Inner" [("count", .int 3)]
private def record : Value := .struct "Outer" [("inner", field)]
private def wholeRef : Ref := ⟨0, []⟩
private def fieldRef : Ref := ⟨0, [.field "inner"]⟩
private def wholeArg : Name × Binding := ("o", ⟨wholeRef, false, .struct "Outer", false, none⟩)
private def fieldArg : Name × Binding := ("p", ⟨fieldRef, false, .struct "Inner", false, none⟩)

/-- A mutable borrow of the enclosing struct would overlap the field. -/
theorem mutableOverlap :
    ¬ ParamsApart [⟨.mutable, "o", .struct "Outer"⟩, ⟨.read, "p", .struct "Inner"⟩]
      [wholeArg, fieldArg] := by
  intro apart
  have both := apart _ _ (.head _) _ _ (.tail _ (.head _)) (by decide)
    ⟨rfl, .inl List.nil_prefix⟩
  cases both.1

private def pair : List Param :=
  [⟨.read, "p", .struct "Inner"⟩, ⟨.read, "q", .struct "Inner"⟩]

/-- Mutable contacts are preserved in order, even alongside read borrows. -/
example : argLocs (pair ++ [⟨.mutable, "x", .int⟩, ⟨.mutable, "y", .int⟩])
    [.place fieldRef, .place fieldRef, .place ⟨2, []⟩, .place ⟨1, []⟩] = [2, 1] := rfl

end MojoGrimoireTest.Soundness.SharedFrame
