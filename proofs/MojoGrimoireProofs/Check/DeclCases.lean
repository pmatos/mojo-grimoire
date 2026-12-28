import MojoGrimoireProofs.Check.RefPlaceReads

/-!
What an accepted declaration of a variable (`MojoGrimoire.Check.checkDecl`)
implies about the checker's state (ADR-2026-12-04-1042). The type may be
declared, holds no pointer (`holdsPointer`), and is not that of a function
whose parameter has a hidden origin (`takesReference`); for `checkDecl`, it is
no array of borrowed list iterators either (`iteratorArray`). A proof
elsewhere reaches `checkDecl` and `checkDeclInput` through these lemmas.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput RefFacts

/-- How a declaration holds a value of the initializer `e`: as the binding
of one iteration of a `for`, or as an owned variable. It leaves out the
`$takeFirst` of a field that is a hidden list (`isHeldField`), whose value
`checkDecl` holds as owned and this as an iteration. -/
def initialAccess (init : Option Expr) : Access :=
  match init with
  | some (.call rangeNext _) | some (.withDrops (.call rangeNext _) _ _ _) => Access.iteration
  | some (.method _ "$takeFirst" _) | some (.withDrops (.method _ "$takeFirst" _) _ _ _) =>
    .iteration
  | _ => .owned

/-- What a declaration checks of its initializer, if it has one: its value,
at the declared type. -/
def initialValue (prog : Program) (t : Ty) : Option Expr → CheckM Unit
  | some e => checkInitValue prog t e (checkExpr prog e)
  | none => pure ()

/-- An accepted declaration has a fresh name, and changes the state only as
the check of its initializer does. -/
theorem checkDeclInput_ok {prog : Program} {x : Name} {t : Ty} {init : Option Expr} {s s' : State}
    (visible : rejectTypeName prog t = pure ()) (declarable : ∀ held, declarableTy prog t held = true)
    (noRef : takesReference t = false) (noPointer : holdsPointer t = false)
    (ok : (checkDeclInput prog x t init).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (initialValue prog t init).run s = .ok ((), s') := by
  have fresh {own j k : CheckM Unit} {err : CheckError}
      (run : (if s.vars.any (·.name == x) then typedFirst own (throw err) >>= fun (_ : Unit) => j else k).run s = .ok ((), s')) :
      s.vars.any (·.name == x) = false := by
    cases present : s.vars.any (·.name == x) with
    | false => rfl
    | true =>
      simp only [present, ite_true] at run
      obtain ⟨_, _, dup, _⟩ := bind_success run
      exact absurd dup (typedFirst_throw _ _ _ _ _)
  have names (absent : s.vars.any (·.name == x) = false) : ∀ v ∈ s.vars, v.name ≠ x := fun v mem eq =>
    (List.any_eq_false.mp absent v mem) (by simp [eq])
  unfold checkDeclInput at ok
  with_reducible rw [visible] at ok
  with_reducible rw [pure_bind] at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, never, _⟩ := bind_success ok
    cases never
  cases init with
  | none =>
    obtain ⟨_, _, ⟨⟩, input⟩ := bind_success ok
    have absent := fresh input
    simp only [absent, Bool.false_eq_true, ite_false, declarable, Bool.true_or, ite_true,
      leavesOrigin_plain noPointer, Bool.and_false, bind_pure_unit] at input
    exact ⟨names absent, input⟩
  | some e =>
    simp only [noRef, Bool.and_false, Bool.false_eq_true, ite_false] at ok
    obtain ⟨_, _, ⟨⟩, input⟩ := bind_success ok
    have absent := fresh input
    simp only [absent, Bool.false_eq_true, ite_false, declarable, Bool.true_or, ite_true,
      noPointer, leavesOrigin_plain noPointer, Bool.and_false, Bool.false_and, bind_pure_unit] at input
    exact ⟨names absent, input⟩

/-- An accepted declaration that owns its value adds a slot for its fresh
name to the state that the check of its initializer leaves, unless that is
the state of a handler that no error reaches (`State.phantom`). The slot holds
a value when there is an initializer. -/
theorem checkDecl_ok {prog : Program} {x : Name} {t : Ty} {init : Option Expr} {s s' : State}
    (visible : rejectTypeName prog t = pure ()) (declarable : ∀ held, declarableTy prog t held = true)
    (noRef : takesReference t = false) (noIter : iteratorArray t = false) (noPointer : holdsPointer t = false)
    (ok : (checkDecl prog x t init).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ ∃ mid, (initialValue prog t init).run s = .ok ((), mid) ∧
      (mid.phantom = false → initialAccess init = .owned →
        s' = {mid with vars := ⟨x, t, .owned, if init.isSome then [] else [[]], [],
          if init.isSome then [[]] else [], [], []⟩ :: mid.vars}) := by
  unfold checkDecl at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, never, _⟩ := bind_success ok
    cases never
  split at ok
  · obtain ⟨_, _, never, _⟩ := bind_success ok
    cases never
  split at ok
  · obtain ⟨_, _, never, _⟩ := bind_success ok
    cases never
  obtain ⟨_, mid, input, rest⟩ := bind_success ok
  obtain ⟨names, value⟩ := checkDeclInput_ok visible declarable noRef noPointer input
  refine ⟨names, mid, value, fun reached owned => ?_⟩
  cases init with
  | none =>
    cases rest
    rfl
  | some e =>
    simp only [noIter, Bool.false_eq_true, ite_false, pure_bind] at rest
    cases rest
    simp only [State.holding, reached, Bool.false_eq_true, ite_false, ite_self]
    split <;> first | (next eq => cases eq; cases owned; done) | rfl

end MojoGrimoire.Check
