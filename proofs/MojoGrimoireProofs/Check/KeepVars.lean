import MojoGrimoireProofs.Check.ElaborationTypeRead
import MojoGrimoireProofs.Check.ElaborationDropRead
import MojoGrimoireProofs.Check.ElementRead
import MojoGrimoireProofs.Check.ArgOrderFacts

/-!
Checks that preserve reachability and every variable record. A check may
record changes, invalidate references, switch its phase for a while or
record instantiation events. A check that can only fail, such as the diagnostic a misfit
reports after typing its operands, leaves them too. Probes that read the
state to decide a type, a location or an order leave the whole state.
The expression and statement facts of `MojoGrimoire.Check.KeepExpr` and
`MojoGrimoire.Check.KeepStmt` are built from these.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- Each successful run preserves the variable records and reachability. -/
abbrev SameVars {α : Type} (act : CheckM α) := Preserves (fun s => (s.vars, s.live)) act

theorem SameVars.vars {α : Type} {act : CheckM α} (kept : SameVars act) : Preserves State.vars act :=
  fun s out a ok => congrArg Prod.fst (kept s out a ok)

theorem SameVars.live {α : Type} {act : CheckM α} (kept : SameVars act) : Preserves State.live act :=
  fun s out a ok => congrArg Prod.snd (kept s out a ok)

/-- A check named once, as a join point that a check is written with, and
run in several places keeps the variables everywhere it runs once it
keeps them where it is defined: so it is walked once. -/
theorem SameVars.share0 {P : Prop} {α : Type} (act : CheckM α) (kept : SameVars act)
    (rest : SameVars act → P) : P := rest kept

theorem SameVars.share1 {P : Prop} {α β : Type} (jp : β → CheckM α) (kept : ∀ r, SameVars (jp r))
    (rest : (∀ r, SameVars (jp r)) → P) : P := rest kept

theorem SameVars.share2 {P : Prop} {α β γ : Type} (jp : β → γ → CheckM α)
    (kept : ∀ r q, SameVars (jp r q)) (rest : (∀ r q, SameVars (jp r q)) → P) : P := rest kept

/-- A check that never succeeds preserves every observation. -/
theorem Preserves.never {α view : Type} {observe : State → view} {act : CheckM α}
    (fails : ∀ s out a, act.run s ≠ .ok (a, out)) : Preserves observe act :=
  fun s out a ok => absurd ok (fails s out a)

/-- A recovery runs from the state the failed check started in. -/
theorem Preserves.tryCatch {α view : Type} {observe : State → view} {act : CheckM α}
    {handler : CheckError → CheckM α} (body : Preserves observe act)
    (caught : ∀ e, Preserves observe (handler e)) : Preserves observe (tryCatch act handler) := by
  intro s out a run
  change Except.tryCatch (act.run s) (fun e => (handler e).run s) = _ at run
  cases h : act.run s with
  | ok pair =>
    rw [h] at run
    cases run
    exact body s _ _ h
  | error e =>
    rw [h] at run
    exact caught e s out a run

/-- A step that changes only parts of the state the observation ignores. -/
theorem Preserves.modify {view : Type} {observe : State → view} {f : State → State}
    (same : ∀ s, observe (f s) = observe s) : Preserves observe (modify f : CheckM PUnit) := by
  intro s out a run
  cases run
  exact same s

theorem Preserves.ite {α view : Type} {observe : State → view} (c : Prop) [Decidable c]
    {a b : CheckM α} (ha : Preserves observe a) (hb : Preserves observe b) :
    Preserves observe (if c then a else b) := by
  split <;> assumption

theorem Preserves.rejectAfter {α view : Type} {observe : State → view} (typing : CheckM Unit)
    (err : CheckError) : Preserves observe (rejectAfter (α := α) typing err) :=
  Preserves.never (no_reject_after typing err)

theorem Preserves.typedFirst {α view : Type} {observe : State → view} (typing : CheckM Unit)
    {act : CheckM α} (check : Preserves observe act) : Preserves observe (typedFirst typing act) :=
  fun s out a ok => check s out a (typed_first_ok typing act s out a ok)

theorem Preserves.copyLast {α view : Type} {observe : State → view} {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (copyLast act) :=
  fun s out a ok => check s out a (copy_last_ok act s out a ok)

theorem Preserves.callOrder {α view : Type} {observe : State → view} (typing : CheckM Unit)
    (arity : Option CheckError) (locs : List PassedLoc) {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (callOrder typing arity locs act) :=
  fun s out a ok => check s out a (order_ok typing arity locs act s out a ok)

/-- A check that succeeds exactly where one that keeps an observation does
keeps it too. -/
theorem Preserves.agrees {α view : Type} {observe : State → view} {act act' : CheckM α}
    (check : Preserves observe act) (same : SameOk act' act) : Preserves observe act' :=
  fun s out a ok => check s out a ((same s _).mp ok)

theorem Preserves.deferMatch {α view : Type} {observe : State → view}
    (rest : CheckError → CheckM Unit) {act : CheckM α} (check : Preserves observe act) :
    Preserves observe (deferMatch rest act) :=
  Preserves.agrees check (deferMatch_agrees rest act)

theorem Preserves.deferMatch? {α view : Type} {observe : State → view}
    (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit) {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (deferMatch? rest typing act) :=
  Preserves.agrees check (deferMatch?_agrees rest typing act)

theorem Preserves.deferList? {α view : Type} {observe : State → view} (retry : Bool)
    (rest : Option (CheckError → CheckM Unit)) (typing : CheckM Unit) {act : CheckM α}
    (check : Preserves observe act) : Preserves observe (deferList? retry rest typing act) :=
  Preserves.agrees check (deferList?_agrees retry rest typing act)

theorem Preserves.rejectMisfit {view : Type} {observe : State → view} (misfit : Option CheckError)
    (typing : CheckM Unit) : Preserves observe (rejectMisfit misfit typing) := by
  cases misfit with
  | none => exact Preserves.pure _
  | some err => exact Preserves.rejectAfter typing err

theorem Preserves.forM {α view : Type} {observe : State → view} (xs : List α) (f : α → CheckM Unit)
    (each : ∀ a ∈ xs, Preserves observe (f a)) : Preserves observe (xs.forM f) := by
  induction xs with
  | nil => exact Preserves.pure _
  | cons a rest ih =>
    show Preserves observe (f a >>= fun _ => rest.forM f)
    exact (each a (.head _)).bind fun _ => ih fun b mem => each b (.tail _ mem)

theorem Preserves.mapM {α β view : Type} {observe : State → view} (xs : List α) (f : α → CheckM β)
    (each : ∀ a ∈ xs, Preserves observe (f a)) : Preserves observe (xs.mapM f) := by
  induction xs with
  | nil => exact Preserves.pure _
  | cons a rest ih =>
    rw [List.mapM_cons]
    exact (each a (.head _)).bind fun _ =>
      (ih fun b mem => each b (.tail _ mem)).bind fun _ => Preserves.pure _

/-- A check that sets back the state it read, then goes on. -/
theorem Preserves.restoring {α β view : Type} {observe : State → view} (act : State → CheckM α)
    (cont : PUnit → CheckM β) (tail : ∀ u, Preserves observe (cont u)) :
    Preserves observe (get >>= fun s => act s >>= fun _ => set s >>= cont) := by
  intro s out b run
  obtain ⟨s0, mid, got, rest⟩ := bind_success run
  cases got
  obtain ⟨_, mid', _, rest⟩ := bind_success rest
  obtain ⟨u, mid'', set, last⟩ := bind_success rest
  cases set
  exact tail _ _ _ _ last

/-- A check that sets back the state it read. -/
theorem Preserves.restored {α view : Type} {observe : State → view} (act : State → CheckM α) :
    Preserves observe (get >>= fun s => act s >>= fun _ => (set s : CheckM PUnit)) := by
  intro s out b run
  obtain ⟨s0, mid, got, rest⟩ := bind_success run
  cases got
  obtain ⟨_, mid', _, last⟩ := bind_success rest
  cases last
  rfl

/-- Closes a step of a check that a known fact covers; each module adds
the facts it proves. -/
syntax "keep_leaf" : tactic

macro_rules | `(tactic| keep_leaf) => `(tactic| assumption)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply_assumption -symm -exfalso)
macro_rules | `(tactic| keep_leaf) => `(tactic| (with_reducible apply Preserves.modify; intro; rfl))

/-- Closes a step of a check that is itself a bind; tried before the bind
is split. -/
syntax "keep_bind_leaf" : tactic

macro_rules | `(tactic| keep_bind_leaf) => `(tactic| with_reducible exact Preserves.restored _)
macro_rules | `(tactic| keep_bind_leaf) => `(tactic| ((with_reducible apply Preserves.restoring) <;> intros))

/-- Walks a check named by a `let` or `have` once, where it is defined. -/
macro "keep_share" : tactic => `(tactic| (with_reducible intro jp; first
  | (refine SameVars.share2 jp ?_ fun _ => ?_; with_reducible intros; simp -zeta only [jp]; all_goals try clear_value jp)
  | (refine SameVars.share1 jp ?_ fun _ => ?_; with_reducible intros; simp -zeta only [jp]; all_goals try clear_value jp)
  | (refine SameVars.share0 jp ?_ fun _ => ?_; simp -zeta only [jp]; all_goals try clear_value jp)
  | try clear_value jp))

/-- Walks the steps of a check that keep an observation: its binds,
branches and loops, its recoveries, the combinators that order its
errors, and its steps that `keep_leaf` closes. A check named by a `let`
or `have`, such as a join point of `do` notation, is walked once where it
is defined rather than at each place it runs. The other steps are left
as goals. -/
macro "keep_steps" : tactic => `(tactic| repeat' first
  | with_reducible exact Preserves.pure _
  | with_reducible exact Preserves.get
  | with_reducible exact Preserves.throw _
  | with_reducible exact Preserves.rejectAfter _ _
  | with_reducible exact Preserves.rejectMisfit _ _
  | keep_share
  | (show SameVars _; lift_lets; keep_share)
  | keep_bind_leaf
  | ((with_reducible apply Preserves.bind) <;> intros)
  | keep_leaf
  | ((with_reducible apply Preserves.loop) <;> intros)
  | ((with_reducible apply Preserves.forM) <;> intros)
  | ((with_reducible apply Preserves.mapM) <;> intros)
  | ((with_reducible apply Preserves.tryCatch) <;> intros)
  | with_reducible apply Preserves.typedFirst
  | with_reducible apply Preserves.copyLast
  | with_reducible apply Preserves.callOrder
  | with_reducible apply Preserves.deferMatch?
  | with_reducible apply Preserves.deferList?
  | with_reducible apply Preserves.deferMatch
  | with_reducible apply Preserves.ite
  | dsimp -zeta only
  | split
  | dsimp only)

theorem lift_readonly {α : Type} (m : Except CheckError α) : ReadOnly (lift m) :=
  Preserves.lift m

theorem mark_readonly : ReadOnly mark := by
  unfold mark
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact mark_readonly.observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (lift_readonly _).observed)

end MojoGrimoire.Check.Untouched
