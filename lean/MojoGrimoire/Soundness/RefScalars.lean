import MojoGrimoire.Soundness.RefPlaces
import MojoGrimoire.Soundness.ScalarArgs
import MojoGrimoire.Soundness.ScalarStore

/-!
Reads and writes through a reference to an `Int` or a `Bool` variable. A
variable bound with `ref` to a variable `y` is bound to `y`'s own reference
(`At`), so it shares `y`'s cell. A read of it loads that cell
(`readRefVar`). An assignment `r = e` to it first reads the referent, then
evaluates `e`, then locates `r` again (`assignRef_eq`), and the run
overwrites `y`'s cell with a scalar of its type (`execRefAssign`). The cell
must hold a value on entry, even when `e` would give it a new one, and `e`
may itself change the cell, through a call that is passed `y` `mut`.

The facts are stated over the bindings of the run and a cell of its store,
and not over the frame that relates them to the variables of the checker
(`ScalarFrame`). Step 2 of #37 restates that frame next, so that bindings
may share a cell (`37-2-frame`), and these facts do not change with it.
That step and then the proof of references to `Int` and `Bool`
(`RefFunctions`, the feature PR of step 2) use them for reads, for `r = e`
and for `r += e`. Nothing uses them yet, and they admit no new program.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A reference that lies at a variable is that variable's own reference. -/
theorem At.var_ref {env : Env} {y : Name} {r : Ref} {c : Binding} (origin : At env (.var y) r)
    (held : env.lookup y = some c) : r = c.ref := by
  cases origin with
  | var found => rw [held] at found; cases found; rfl

/-- A read of a variable bound to a reference at the variable `y` loads the
part of the cell that `y` names, and changes nothing. -/
theorem readRef_var {env : Env} {x y : Name} {b c : Binding} (bound : env.lookup x = some b)
    (origin : At env (.var y) b.ref) (held : env.lookup y = some c) {m : Machine} {cell w : Value}
    {t : Ty} (slot : m.store[c.ref.loc]? = some cell) (part : cell.get c.ref.path = some w)
    (typed : ScalarValue t w) (prog : Program) (fuel : Nat) :
    ReadOnly (evalExpr prog fuel env (.place (.var x))) m w := by
  rw [← origin.var_ref held] at slot part
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => exact ((readVariableRef bound prog n m).bind (readPart slot part typed)).nested 1

/-- *Reading through a reference.* A variable bound to a reference at the
variable `y`, whose cell holds a scalar of the type `t` where `y` names it,
reads as `y` does: its value is that scalar, its operand is `y`'s place,
and neither changes the store. -/
theorem readRefVar {env : Env} {x y : Name} {b c : Binding} (bound : env.lookup x = some b)
    (origin : At env (.var y) b.ref) (held : env.lookup y = some c) {m : Machine} {cell w : Value}
    {t : Ty} (slot : m.store[c.ref.loc]? = some cell) (part : cell.get c.ref.path = some w)
    (typed : ScalarValue t w) (prog : Program) (fuel : Nat) :
    ScalarEvaluation prog fuel env m (.place (.var x)) t := by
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

/-- *The order of a write through a reference.* The assignment `x = e`,
where `x` is bound with `ref`, reads the referent first, then evaluates
`e`, then locates `x`. -/
theorem assignRef_eq {prog : Program} {env : Env} {x : Name} {b : Binding}
    (bound : env.lookup x = some b) (alias : b.alias = true) (locate : Place → EvalM Ref)
    (operand : Expr → EvalM Operand) (load : Operand → EvalM Value) (eval : Expr → EvalM Value)
    (e : Expr) :
    assignTo prog env locate operand load eval (.var x) e = (do
      discard (readRef b.ref (elements := false))
      let v ← eval e
      pure (v, ← locate (.var x))) := by
  simp only [assignTo, splitPlace, bound, alias, ite_true, Interp.intElem, fixIndices, locatedDrops_self,
    pure_bind]

/-- *Writing through a reference.* Let `x` be bound with `ref` to a
reference at the variable `y`, whose cell at `loc` holds a scalar of the
type `t` on entry, and let `e` give a value of `t`, changing at most the
scalars of the variables in scope. Then `x = e` keeps the variables, and
leaves the store that `e` left with `y`'s cell overwritten by a scalar of
the type `t`. -/
theorem execRefAssign {prog : Program} {env : Env} {x y : Name} {b c : Binding} {loc : Nat}
    (bound : env.lookup x = some b) (alias : b.alias = true) (origin : At env (.var y) b.ref)
    (held : env.lookup y = some c) (root : c.ref = ⟨loc, []⟩) {m : Machine} {w : Value} {t : Ty}
    (slot : m.store[loc]? = some w) (typed : ScalarValue t w) {e : Expr} {fuel : Nat}
    (value : ∀ n ≤ fuel, Executes (evalExpr prog n env e) m
      (fun v store => ValueOf t v ∧ Overwrites env m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs env (.assign (.var x) e)) m (fun env' store =>
      env' = env ∧ ∃ mid w', Overwrites env m.store mid ∧ ScalarValue t w' ∧ store = mid.set! loc w') := by
  have at_ : b.ref = ⟨loc, []⟩ := (origin.var_ref held).trans root
  have scalar : t = .int ∨ t = .bool := by cases typed <;> simp
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    apply Executes.nested 1
    simp only
    rw [assignRef_eq bound alias]
    have entry : ReadOnly (discard (readRef b.ref (elements := false))) m () := by
      simp only [discard]
      rw [at_]
      exact (readRoot slot typed false).bind (ReadOnly.pure _ m)
    simp only [bind_assoc]
    apply entry.bindExec
    apply (value n (Nat.le_succ n)).bind
    rintro v s ⟨hv, grown⟩
    simp only [pure_bind]
    apply (readVariableRef bound prog n s).bindExec
    rw [at_]
    obtain ⟨old, prior, hold⟩ := grown.scalar slot typed
    apply (inspectRoot prior).bindExec
    apply (writeRoot prior v.narrow).bind
    intro _ state stored
    have done : Executes (pure env) state (fun env' store =>
        env' = env ∧ ∃ mid w', Overwrites env m.store mid ∧ ScalarValue t w' ∧ store = mid.set! loc w') :=
      Executes.pure ⟨rfl, s.store, v.narrow, grown, (hv.scalar scalar).narrow, stored⟩
    have kept : old.empty = false := by cases hold <;> rfl
    simp only [kept]
    exact (destroyScalar hold prog n state).bindExec done

end MojoGrimoire.Soundness
