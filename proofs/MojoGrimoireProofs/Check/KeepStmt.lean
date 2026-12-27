import MojoGrimoireProofs.Check.KeepExpr
import MojoGrimoireProofs.Check.StmtCases

/-!
A step keeps a variable steady when it keeps the variable's record and
the names of all the variables. A step that keeps every record keeps each
variable steady. Setting a record, marking a move and transferring a
place keep steady every variable but the one they change, and the checks
of what may end, of a constructed value and of the elements of a literal
read the state. The simple statements of
`MojoGrimoire.Check.KeepSimple` are built from these.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 use
this module through the statement induction of
`MojoGrimoire.Check.KeepBlock`.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- The record of the variable `x` and the names of all the variables, where an error can reach the state. -/
def steadyView (x : Name) (s : State) : Bool × Option VarState × List Name :=
  (s.phantom, if s.phantom then (none, []) else (visible x s, s.vars.map VarState.name))

/-- Each successful run keeps the record of `x` and the names of all the variables, where an error can reach
the state. -/
abbrev Steady (x : Name) {α : Type} (act : CheckM α) := Preserves (steadyView x) act

theorem SameVars.steady {α : Type} {act : CheckM α} (x : Name) (kept : SameVars act) : Steady x act :=
  fun s out a run => by
    have reached := kept.phantom s out a run
    cases quiet : s.phantom with
    | true => simp only [steadyView, reached, quiet, ite_true]
    | false => simp only [steadyView, reached, quiet, visible, kept.vars s out a quiet run]

/-- A check that ends in an error, whatever comes before it. -/
theorem Preserves.bindThrow {α β view : Type} {observe : State → view} (act : CheckM α) (err : CheckError) :
    Preserves observe (act >>= fun _ => (throw err : CheckM β)) := by
  intro s out b run
  obtain ⟨_, _, _, last⟩ := bind_success run
  cases last

theorem lookup_name {x : Name} {s t : State} {v : VarState} (run : (lookup x).run s = .ok (v, t)) :
    v.name = x := by
  cases found : s.vars.find? (·.name == x) with
  | none => simp [lookup, findVar, found] at run; cases run
  | some w =>
    simp [lookup, findVar, found] at run
    cases run
    simpa using List.find?_some found

/-- What follows a lookup may use the name of the record it found. -/
theorem Preserves.lookupBind {β view : Type} {observe : State → view} {x : Name} {k : VarState → CheckM β}
    (tail : ∀ v, v.name = x → Preserves observe (k v)) : Preserves observe (lookup x >>= k) := by
  intro s out b run
  obtain ⟨v, mid, got, rest⟩ := bind_success run
  have same : mid = s := readonly_lookup x _ _ _ got
  subst same
  exact tail v (lookup_name got) _ _ _ rest

macro_rules | `(tactic| keep_leaf) => `(tactic| (apply SameVars.steady; keep_leaf))
macro_rules | `(tactic| keep_bind_leaf) => `(tactic| with_reducible exact Preserves.bindThrow _ _)
macro_rules | `(tactic| keep_bind_leaf) => `(tactic| ((with_reducible apply Preserves.lookupBind) <;> intros))
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (throw_readonly _ _).observed)

theorem setVar_names (v : VarState) : (vs : List VarState) →
    (setVar.go v vs).map VarState.name = vs.map VarState.name
  | [] => rfl
  | w :: ws => by
    by_cases same : w.name = v.name
    · simp [setVar.go, same]
    · simp [setVar.go, same, setVar_names v ws]

theorem setVar_steady {x : Name} {v : VarState} (other : v.name ≠ x) : Steady x (setVar v) := by
  intro s out a run
  cases run
  show (s.phantom, if s.phantom then _ else
      (visible x { s with vars := setVar.go v s.vars }, (setVar.go v s.vars).map VarState.name)) = _
  simp only [steadyView, visible, setVar_other x v other, setVar_names]

theorem markMoved_steady (prog : Program) {x : Name} {q : Place} (other : (splitPlace q).1 ≠ x) :
    Steady x (markMoved prog q) := by
  unfold markMoved
  keep_steps
  all_goals (apply setVar_steady; simp_all)

theorem givesValue_readonly (prog : Program) : ∀ e, ReadOnly (givesValue prog e)
  | .method .. => by unfold givesValue; keep_steps
  | .withDrops e .. | .temp _ e => by unfold givesValue; exact givesValue_readonly prog e
  | .callValue t .. => by cases t <;> exact Preserves.pure _
  | .int _ | .num _ | .funRef _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary .. | .call .. | .list .. | .listInit .. => Preserves.pure _

theorem fieldOfValue_readonly (prog : Program) : ∀ p, ReadOnly (fieldOfValue prog p)
  | .field p f => by
    intro s out b run
    unfold fieldOfValue at run
    obtain ⟨_, _, got, run⟩ := bind_success run
    cases got
    obtain ⟨t, mid, -, run⟩ := bind_success run
    obtain ⟨_, _, set, run⟩ := bind_success run
    cases set
    split at run
    · cases run; rfl
    · split at run
      · exact givesValue_readonly prog _ _ _ _ run
      · exact fieldOfValue_readonly prog p _ _ _ run
  | .var _ | .index .. | .transferred _ | .deref .. => Preserves.pure _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (fieldOfValue_readonly _ _).observed)

/-- Asking for the type of a place, and then going back, changes nothing. -/
theorem askType_readonly {α : Type} (prog : Program) (q : Place) (f : Ty → α) :
    ReadOnly (do let s ← get; let t ← placeTy prog q; set s; pure (f t) : CheckM α) := by
  intro s out b run
  obtain ⟨_, _, got, run⟩ := bind_success run
  cases got
  obtain ⟨t, mid, -, run⟩ := bind_success run
  cases run
  rfl

theorem fieldOfSubscript_readonly (prog : Program) (p : Place) : ReadOnly (fieldOfSubscript prog p) := by
  fun_induction fieldOfSubscript prog p with
  | case1 | case2 | case3 => exact askType_readonly prog _ _
  | case4 | case6 => exact Preserves.pure _
  | case5 => assumption

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (fieldOfSubscript_readonly _ _).observed)

theorem heldByValue_readonly (prog : Program) (p : Place) : ReadOnly (heldByValue prog p) := by
  unfold heldByValue
  split
  case h_3 => exact Preserves.pure _
  all_goals
    refine (givesValue_readonly prog _).bind fun _ => ?_
    split
    · exact Preserves.pure _
    · exact askType_readonly prog _ _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (heldByValue_readonly _ _).observed)

theorem requireTransferable_readonly (prog : Program) (p : Place) : ReadOnly (requireTransferable prog p) := by
  unfold requireTransferable rejectOriginless
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (requireTransferable_readonly _ _).observed)

theorem transferPlace_steady (prog : Program) {x : Name} {q : Place} (other : (splitPlace q).1 ≠ x) :
    Steady x (transferPlace prog q) := by
  unfold transferPlace
  keep_steps
  all_goals exact markMoved_steady prog other

theorem checkPartEnd_readonly (prog : Program) (v : VarState) (path : Path) :
    ReadOnly (checkPartEnd prog v path) := by
  unfold checkPartEnd
  keep_steps

theorem checkDeath_readonly (prog : Program) (v : VarState) (path : Path) : ReadOnly (checkDeath prog v path) := by
  unfold checkDeath flowCheckAt
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkDeath_readonly _ _ _).observed)

theorem checkEnd_readonly (prog : Program) (v : VarState) : ReadOnly (checkEnd prog v) := by
  unfold checkEnd
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkPartEnd_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkEnd_readonly _ _).observed)

theorem checkExit_readonly (prog : Program) : ReadOnly (checkExit prog) := by
  unfold checkExit flowCheck flowCheckAt
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rejectOriginNames_readonly _ _).observed)

theorem rejectTypeName_readonly (prog : Program) (t : Ty) : ReadOnly (rejectTypeName prog t) := by
  unfold rejectTypeName
  keep_steps

theorem literalElem_readonly (prog : Program) (fit : Fit) (t : Ty) (n : Nat) :
    ReadOnly (literalElem prog fit t n) := by
  unfold literalElem
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkExit_readonly _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkConstructed_readonly _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (rejectTypeName_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (literalElem_readonly _ _ _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| ((with_reducible apply misfitFirst_preserves) <;> intros))

end MojoGrimoire.Check.Untouched
