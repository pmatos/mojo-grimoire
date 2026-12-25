import MojoGrimoireProofs.Soundness.RefPlaces
import MojoGrimoireProofs.Soundness.ScalarArgs
import MojoGrimoireProofs.Soundness.ScalarStore
import MojoGrimoireProofs.Soundness.PlainValue

/-!
Reads and writes through a reference to an `Int` or a `Bool` variable. A
variable bound with `ref` to a variable `y` is bound to `y`'s own reference
(`At`), so it shares `y`'s cell. A read of it loads that cell
(`readRefVar`). An assignment `r = e` to it first reads the referent, then
evaluates `e`, then locates `r` (`assignRef_eq`), and the run
overwrites `y`'s cell with a scalar of its type (`execRefAssign`). The cell
must hold a value on entry, even when `e` would give it a new one, and `e`
may itself change the cell, through a call that is passed `y` `mut`.

The facts are stated over the bindings of the run and a cell of its store,
and not over the frame that relates them to the variables of the checker
(`ScalarFrame`). Step 2 of #37 restated that frame so that bindings may
share a cell (`37-2-frame`), and these facts did not change with it.
`RefRead` uses `readRefVar` for reads through a reference in the frame,
and `RefWrite` uses `execRefAssign` for writes, `r = e`.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A read of a variable bound to a reference at the variable `y` loads the
part of the cell that `y` names, and changes nothing. -/
theorem readRef_var {env : Env} {x y : Name} {b c : Binding} (bound : env.lookup x = some b)
    (origin : At env (.var y) b.ref) (held : env.lookup y = some c) {m : Machine} {cell w : Value}
    {t : Ty} (slot : m.store[c.ref.loc]? = some cell) (part : cell.part c.ref.path = some w)
    (typed : ScalarValue t w) (prog : Program) (fuel : Nat) :
    ReadOnly (evalExpr prog fuel env (.place (.var x))) m w := by
  rw [← origin.var_ref held] at slot part
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    rw [evalExpr_place]
    exact ((variableResult bound prog n m).bind
      ((readPart slot part typed).bind (copiedScalar typed prog n _ m))).nested 1

/-- *Reading through a reference.* A variable bound to a reference at the
variable `y`, whose cell holds a scalar of the type `t` where `y` names it,
reads as `y` does: its value is that scalar, its operand is `y`'s place,
and neither changes the store. -/
theorem readRefVar {fields : List Ref} {env : Env} {x y : Name} {b c : Binding} (bound : env.lookup x = some b)
    (origin : At env (.var y) b.ref) (held : env.lookup y = some c) {m : Machine} {cell w : Value}
    {t : Ty} (slot : m.store[c.ref.loc]? = some cell) (part : cell.part c.ref.path = some w)
    (typed : ScalarValue t w) (prog : Program) (fuel : Nat) :
    ScalarEvaluationAt fields prog fuel env m (.place (.var x)) t := by
  have value (k : Nat) : Gives (evalExpr prog k env (.place (.var x))) m (ValueOf t) :=
    ⟨w, typed.valueOf, readRef_var bound origin held slot part typed prog k⟩
  refine ⟨(value fuel).exec, ?_, ?_⟩
  · have loc : OperandAt m.store t (.loc c.ref) := .loc slot part typed
    rw [← origin.var_ref held] at loc
    exact (Gives.exec (q := OperandAt m.store t) ⟨_, loc, operandVar bound prog fuel m⟩).weaken
      fun _ _ ⟨h, grown⟩ => ⟨h.overwrite grown, grown⟩
  · cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      exact Gives.exec (((value n).bind fun v h => Gives.pure (post := Returns _) m ⟨v, rfl, h⟩).nested 1)

/-- A location that holds a scalar is not in memory with a number of places. -/
theorem inMemory_scalar {m : Machine} {loc : Nat} {path : List Step} {w : Value} {t : Ty} (slot : m.store[loc]? = some w)
    (typed : ScalarValue t w) : ReadOnly (inMemory ⟨loc, path⟩) m false := by
  refine ReadOnly.ofStep fun depth => ?_
  unfold inMemory
  rw [runStepBind, runStepGet]
  simp only [slot]
  cases typed <;> simp <;> rfl

/-- *The order of a write through a reference.* The assignment `x = e`,
where `x` is bound with `ref`, reads the referent first, unless it is in
memory with a number of places, then evaluates
`e`, then locates `x` and stores there. -/
theorem assignRef_eq {prog : Program} {env : Env} {x : Name} {b : Binding}
    (bound : env.lookup x = some b) (alias : b.alias = true) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Value) (eval value : Expr → EvalM Value)
    (call : GetterCall) (store : Value → Ref → EvalM Unit) (e : Expr) :
    assignTo prog env locate operand load eval value call store (.var x) e = (do
      let r ← locate (.var x)
      if ← inMemory r then do
        let v ← value e
        store v (← locate (.var x))
      else do
        discard (readRef r (elements := false))
        let v ← value e
        store v (← locate (.var x))) := by
  simp only [assignTo, splitPlace, bound, alias, Option.any_some, ite_true, Interp.intElem, fixIndices,
    locatedDrops_self, pure_bind, partPlace, List.foldl_nil]

/-- *Writing through a reference.* Let `x` be bound with `ref` to a
reference at the variable `y`, whose cell at `loc` holds a scalar of the
type `t` on entry, and let `e` give a value of `t`, changing at most the
scalars of the variables in scope. Then `x = e` keeps the variables, and
leaves the store that `e` left with `y`'s cell overwritten by a scalar of
the type `t`. -/
theorem execRefAssign {prog : Program} {env : Env} {x y : Name} {b c : Binding} {loc : Nat}
    (bound : env.lookup x = some b) (alias : b.alias = true) (origin : At env (.var y) b.ref)
    (held : env.lookup y = some c) (root : c.ref = ⟨loc, []⟩) {m : Machine} {w : Value} {t : Ty}
    (slot : m.store[loc]? = some w) (typed : ScalarValue t w) {e : Expr} (plain : PlainValue e)
    (structs : PlainStructs prog)
    {fuel : Nat} (value : ∀ n ≤ fuel, Executes (evalExpr prog n env e true) m
      (fun v store => ValueOf t v ∧ Overwrites env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.assign (.var x) e)) m (fun env' store =>
      env' = env ∧ ∃ mid w', Overwrites env m.store mid ∧ ScalarValue t w' ∧ store = mid.set! loc w') := by
  have at_ : b.ref = ⟨loc, []⟩ := (origin.var_ref held).trans root
  have scalar : t = .int ∨ t = .bool := by cases typed <;> simp
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    cases itself : assignsSelf (.var x) e with
    | true =>
      obtain ⟨k, run⟩ := execStmt_self (n := n) (refs := refs) (env := env) plain structs itself
      rw [run]
      apply Executes.nested 1
      apply (readVariableRef bound prog k m).bindExec
      rw [at_]
      apply (putBackRoot slot typed).bind
      intro _ state stored
      obtain ⟨bound, same⟩ := getElem?_eq_some_iff.mp slot
      exact Executes.pure ⟨rfl, m.store, w, Overwrites.refl env _, typed, by
        rw [stored]; simp [Array.set!, Array.setIfInBounds, bound, ← same]⟩
    | false =>
    obtain ⟨k, run⟩ := execStmt_assign (n := n) (refs := refs) (env := env) plain structs itself
    rw [run, assignRef_eq bound alias]
    apply Executes.nested 1
    have entry : ReadOnly (discard (readRef b.ref (elements := false))) m () := by
      simp only [discard]
      rw [at_]
      exact (readRoot slot typed false).bind (ReadOnly.pure _ m)
    simp only [bind_assoc]
    apply (readVariableRef bound prog n m).bindExec
    apply (show ReadOnly (inMemory b.ref) m false from at_ ▸ inMemory_scalar slot typed).bindExec
    simp only [Bool.false_eq_true, ite_false, bind_assoc]
    apply entry.bindExec
    apply (value n (Nat.le_succ n)).bind
    rintro v s ⟨hv, grown⟩
    apply (readVariableRef bound prog n s).bindExec
    rw [at_]
    obtain ⟨old, prior, hold⟩ := grown.scalar slot typed
    unfold storeInto
    simp only [bind_assoc]
    apply (inspectRoot prior).bindExec
    apply (writeRoot prior v.narrow).bind
    intro _ state stored
    have kept : old.empty = false := by cases hold <;> rfl
    rw [← bind_assoc]
    refine Executes.bind (q := fun _ store => store = state.store) (Executes.unlessKeptOver (fun _ => rfl) ?_)
      fun _ _ same => Executes.pure ⟨rfl, s.store, v.narrow, grown, (hv.scalar scalar).narrow, same.trans stored⟩
    simp only [kept]
    exact (destroyScalar hold prog k state).executes.weaken fun _ _ h => h.2

end MojoGrimoire.Soundness
