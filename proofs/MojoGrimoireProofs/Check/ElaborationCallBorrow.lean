import MojoGrimoireProofs.Check.ElaborationOperationCleanup

/-!
Captured argument locations survive pre-call destruction for a free call
or a method. A named temporary passed by reference is checked at entry
even when its nominal parameter type normally travels by value.
-/

namespace MojoGrimoire.Check.CallBorrow

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup

/-- The argument retains this variable or the cell that holds its named temporary. -/
def capture (e : Expr) (x : Name) : Prop :=
  e = .place (.var x) ∨ ∃ value, e = .temp x value

/-- Argument forms whose location the callee still reads when it starts. -/
def retainedAtEntry (prog : Program) (param : Param) (arg : Expr) : Bool :=
  (param.conv != .owned && (arg matches .temp _ (.list .int [_]))) || (!passedByValue prog param && param.conv != .out)

/-- A visible, initialized whole variable with any non-alias access mode. -/
def wholeBinding (x : Name) (s : State) : Prop := ∃ v, visible x s = some v ∧
  (∀ origins m subs tmp, v.access ≠ .alias origins m subs tmp) ∧ v.uninit = [] ∧ v.moved = [] ∧ v.pieces = []

/-- Each retained argument refers to a whole binding outside the pre-call release list. -/
def Borrowed (prog : Program) (params : List Param) (args : List Expr) (pre : List Place) (s : State) : Prop :=
  ∀ prm arg, (prm,arg) ∈ params.zip args → retainedAtEntry prog prm arg = true →
    ∃ x, capture arg x ∧ wholeBinding x s ∧ .var x ∉ pre

theorem borrowed_kept (prog : Program) (params : List Param) (args : List Expr) (pre : List Place) (s mid : State)
    (initial : Borrowed prog params args pre s) (released : Consumed pre s mid) : Borrowed prog params args [] mid := by
  intro prm arg paired used
  obtain ⟨x,origin,⟨v,seen,ordinary,u,m,p⟩,kept⟩ := initial prm arg paired used
  exact ⟨x,origin,⟨v,(released.keeps x kept).trans seen,ordinary,u,m,p⟩,by simp⟩

theorem same_type {ps : List Place} {s out : State} (frame : Consumed ps s out) (y : Name) :
    (visible y out).map VarState.ty = (visible y s).map VarState.ty := by
  induction frame with
  | done => rfl
  | @next x ty held touched before after s rest out skip shape tail ih =>
    rw [ih]
    by_cases same : x = y
    · subst y
      have absent : before.find? (·.name == x) = none := by simpa using skip
      simp [visible,shape,readable,vacant,absent]
    · rw [visible_other s x y ty held touched before after (Ne.symm same) shape]

end MojoGrimoire.Check.CallBorrow
