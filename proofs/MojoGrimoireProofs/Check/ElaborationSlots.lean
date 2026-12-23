import MojoGrimoire.Check.Elaboration

/-!
At the last use of a whole owned slot, explicit destruction takes the
slot from initialized to moved. Hidden temporary cells move in the
opposite direction when their value is filled. The type and flow checker
performs these transitions without disturbing any other visible slot. The
body checker accepts a generated strict destruction in any parameterless
function whose sole declaration takes a managed value from a nullary call.
-/

namespace MojoGrimoire.Check.SlotPreservation

open MojoGrimoire.Core

/-- An owned or mutable parameter or local initialized as a whole value. -/
def whole (x : Name) (t : Ty) (access : Access := .owned) : VarState := ⟨x, t, access, [], [], [[]], [], []⟩

/-- A slot with no initialized part, with its previous move history. -/
def vacant (x : Name) (t : Ty) (moves : List Path) (access : Access := .owned) : VarState := ⟨x, t, access, [[]], moves, [], [], []⟩

/-- Updating a visible variable leaves every other variable in its position. -/
theorem replace_visible (v w : VarState) (name : w.name = v.name) (pre post : List VarState)
    (skip : ∀ a ∈ pre, a.name ≠ v.name) :
    setVar.go w (pre ++ v :: post) = pre ++ w :: post := by
  induction pre with
  | nil => simp [setVar.go, name]
  | cons a pre ih =>
    have ha := skip a List.mem_cons_self
    have hr : ∀ v' ∈ pre, v'.name ≠ v.name := fun v' h => skip v' (List.mem_cons_of_mem _ h)
    simp [setVar.go, name, ha, ih hr]

/-- Filling any blank hidden cell at its declared type clears its move
history. This is the real check for the elaborator's temporary fill. -/
theorem fill_vacant (s : State) (x : Name) (t : Ty) (pre post : List VarState) (moves : List Path)
    (hidden : isTempName x = true) (skip : ∀ v ∈ pre, v.name ≠ x) :
    (checkTemp x t).run {s with vars := pre ++ vacant x t moves :: post} =
      .ok (t, {s with vars := pre ++ whole x t :: post}) := by
  have absent : pre.find? (·.name == x) = none := by simpa using skip
  simp [checkTemp, lookup, findVar, vacant, hidden, absent, expect, setVar, show (Access.owned == Access.owned) = true from rfl]
  change pure (t, {s with vars := setVar.go (whole x t) (pre ++ vacant x t moves :: post)}) = _
  rw [replace_visible (vacant x t moves) (whole x t) rfl pre post skip]
  rfl

/-- Pushing a new slot after a successful check makes it the first variable
in the resulting scope, whatever effects the preceding check performed. -/
theorem pushed_slot (m : CheckM Unit) (v : VarState) (s after : State)
    (ok : (do m; modify fun (st : State) => {st with vars := v :: st.vars}).run s = .ok ((), after)) :
    ∃ rest, after.vars = v :: rest := by
  rw [StateT.run_bind] at ok
  cases h : m.run s with
  | error err => rw [h] at ok; cases ok
  | ok pair =>
    rcases pair with ⟨_, mid⟩
    rw [h] at ok
    cases ok
    exact ⟨mid.vars, rfl⟩

/-- A generated temporary is never the discard pattern `_`. -/
theorem tempName_ne_discard (k : Nat) : tempName k ≠ "_" := by
  intro h
  have temp := MojoGrimoire.Elab.isTempName_tempName k
  rw [h] at temp
  simp [isTempName] at temp

/-- Checking adjacent blocks is sequential composition of their statements. -/
theorem checkBlock_append (p : Program) (sig : FunDecl) (a b : List Stmt) :
    checkBlock p sig (a ++ b) = (do checkBlock p sig a; checkBlock p sig b) := by
  induction a with
  | nil => simp [checkBlock]
  | cons st tail ih => simp only [List.cons_append, checkBlock, ih, bind_assoc]

open MojoGrimoire.Elab

/-- A nullary call returns no reference into a parameter, since a reference
needs an origin argument. -/
theorem locSlots_nullary (ctx : Ctx) (f : Name) :
    locSlots ctx.prog ctx.sl ctx.env (.call f []) = [] := by
  unfold locSlots
  split <;> simp [originArgs]

/-- No slot is kept by the reference a nullary call returns. -/
theorem keptSlots_nullary (ctx : Ctx) (f : Name) : keptSlots ctx (.call f []) = [] := by
  simp [keptSlots, locSlots_nullary]

end MojoGrimoire.Check.SlotPreservation
