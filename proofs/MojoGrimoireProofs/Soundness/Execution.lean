import MojoGrimoireProofs.Soundness.ReadOnly

/-!
Postconditions for statement and block execution. A successful call can
allocate or update its store and emit output. It returns the stack depth
it borrowed. At any intermediate step, including a nested operation, it
may stop for one of the reasons that soundness permits (`Ends`). A `return` stops it too, with the
result and the store that a second postcondition describes; it makes no
claim about the stack depth, which the enclosing call restores. Code with
no `return` in it uses the postcondition that no run meets.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Interp

/-- What a run may end with before it has its result: exhaustion, an index
out of bounds, a negative exponent or an operation outside the subset. A
`return` gives a result and store satisfying `ret`. A run is never stuck,
uses no address where no value is, has no data race, calls no `exit` and does not
start the program again, no `break` or `continue` leaves it, and it raises no error
that a caller could catch: no program of the fragments raises one. -/
def Ends (ret : Result → Array Value → Prop) : Signal → Machine → Prop
  | .returned r, m => m.deferred = [] ∧ ret r m.store
  | .error .outOfFuel, _ | .error .indexOutOfBounds, _ | .error .negativePower, _
  | .error (.raised _), _ | .outside _, _ => True
  | .error (.stuck _), _ | .error (.noValueAt ..), _ | .error (.dataRace _), _ | .error (.exited _), _
  | .exited _, _ | .raised .., _ | .restarted, _ => False

/-- A postcondition for a `return` can forget details. -/
theorem Ends.mono {ret ret' : Result → Array Value → Prop} (imp : ∀ r store, ret r store → ret' r store) :
    {e : Signal} → {m : Machine} → Ends ret e m → Ends ret' e m := by
  intro e m h
  cases e with
  | returned r => exact ⟨h.1, imp r m.store h.2⟩
  | error e => cases e <;> exact h
  | _ => exact h

/-- Every location of the machine may be written, there is no other thread, and
no function is left to call at the end. A program makes some memory that may only
be read when it asks for an address, and a thread, or a function to call at its
end, when it calls C, which no program of the fragments does. -/
def Writable (m : Machine) : Prop := m.book.readOnly = [] ∧ m.threads = {} ∧ NothingLeft m.system

/-- Without another thread nothing is noted of an access. -/
theorem Writable.alone {m : Machine} (writable : Writable m) : m.threads.races = none := by rw [writable.2.1]

/-- A signal that a part of a program catches and goes on after. -/
def Caught : Signal → Prop
  | .returned _ | .raised .. => True
  | _ => False

/-- A successful computation gives a result and store satisfying the
postcondition, returns all stack levels, and leaves nothing to die later, as
a `return` does. Any other end is one of `Ends`. What runs next
may write every location. -/
def ExecResult {α : Type} (depth : Nat) (post : α → Array Value → Prop)
    (ret : Result → Array Value → Prop := fun _ _ => False) :
    Except Signal α × Machine → Prop
  | (.ok a, m) => (m.depth = depth ∧ m.deferred = [] ∧ Writable m) ∧ post a m.store
  | (.error e, m) => Ends ret e m ∧ (Caught e → Writable m)

/-- A machine whose memory is `store`, before anything was printed. -/
def atStore (store : Array Value) (depth : Nat := 0) : Machine :=
  ⟨store, #[], depth, Thunk.mk fun _ => [], none, [], none, {}, {}⟩

/-- The stateful computation satisfies its postconditions at every depth,
from a machine where every location may be written. -/
def Executes {α : Type} (act : EvalM α) (m : Machine) (post : α → Array Value → Prop)
    (ret : Result → Array Value → Prop := fun _ _ => False) : Prop :=
  ∀ depth, Writable m → ExecResult depth post ret (act.solo {m with depth, deferred := []})

/-- Leaving out what a computation gives keeps where it ends. -/
theorem Executes.discard {α : Type} {act : EvalM α} {m : Machine} {post ret}
    (exec : Executes act m post ret) :
    Executes (discard act) m (fun _ store => ∃ a, post a store) ret := by
  intro depth writable
  have run := exec depth writable
  rw [show (Functor.discard act : EvalM Unit) = act >>= fun _ => pure () from by
    simp only [Functor.discard, map_const, Function.comp_apply, bind_pure_comp]]
  rw [runReadBind]
  generalize act.solo _ = res at run ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨run.1, a, run.2⟩
  | error e => exact run

/-- The actual run at its starting depth has the specified result, when
nothing waits to die and every location may be written. -/
theorem Executes.run {α : Type} {act : EvalM α} {m post ret} (exec : Executes act m post ret) :
    m.deferred = [] → Writable m → ExecResult m.depth post ret (act.solo m) := by
  intro none writable
  have run := exec m.depth writable
  rwa [show ({m with depth := m.depth, deferred := []} : Machine) = m by rw [← none]] at run

/-- Returning a value preserves the store. -/
theorem Executes.pure {α : Type} {a : α} {m : Machine} {post ret}
    (h : post a m.store) : Executes (pure a) m post ret := fun _ writable => ⟨⟨rfl, rfl, writable⟩, h⟩

/-- The resource error meets every postcondition on successful execution. -/
theorem Executes.out {α : Type} (m : Machine) (post : α → Array Value → Prop)
    {ret : Result → Array Value → Prop} : Executes (fail .outOfFuel) m post ret := fun _ _ => ⟨True.intro, nofun⟩

/-- An index out of bounds meets every postcondition on successful execution. -/
theorem Executes.outOfBounds {α : Type} (m : Machine) (post : α → Array Value → Prop)
    {ret : Result → Array Value → Prop} : Executes (fail .indexOutOfBounds) m post ret := fun _ _ => ⟨True.intro, nofun⟩

/-- Throwing a `return` with a result that meets `ret` meets it. -/
theorem Executes.returned {α : Type} {r : Result} {m : Machine} {post : α → Array Value → Prop}
    {ret : Result → Array Value → Prop} (h : ret r m.store) :
    Executes (throw (.returned r)) m post ret := fun _ writable => ⟨⟨rfl, h⟩, fun _ => writable⟩

/-- A read-only typed expression can enter a stateful continuation. -/
theorem ReadOnly.executes {α : Type} {a : α} {m : Machine} {act : EvalM α} {ret}
    (read : ReadOnly act m a) : Executes act m (fun w store => w = a ∧ store = m.store) ret := by
  intro depth writable
  rcases read depth (by rw [writable.2.1]) with ok | err
  · rw [ok]
    exact ⟨⟨rfl, rfl, writable⟩, rfl, rfl⟩
  · generalize h : act.solo {m with depth, deferred := []} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    exact ⟨trivial, nofun⟩

/-- State changes in the first computation are available to the next one. -/
theorem Executes.bind {α β : Type} {x : EvalM α} {f : α → EvalM β} {m q post ret}
    (first : Executes x m q ret)
    (next : ∀ a (state : Machine), q a state.store → Executes (f a) state post ret) :
    Executes (x >>= f) m post ret := by
  intro depth writable
  rw [runReadBind]
  have prior := first depth writable
  generalize h : x.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a =>
    obtain ⟨same, ok⟩ := prior
    obtain ⟨rfl, none, writable⟩ := same
    exact (next a s ok).run none writable
  | error sig => exact prior

/-- A read-only prefix passes its fixed result to a stateful continuation
in the same machine at each depth. -/
theorem ReadOnly.bindExec {α β : Type} {x : EvalM α} {f : α → EvalM β} {m a post ret}
    (read : ReadOnly x m a) (next : Executes (f a) m post ret) : Executes (x >>= f) m post ret := by
  intro depth writable
  rw [runReadBind]
  rcases read depth (by rw [writable.2.1]) with ok | err
  · rw [ok]
    exact next depth writable
  · generalize h : x.solo {m with depth, deferred := []} = res at err ⊢
    obtain ⟨signal, state⟩ := res
    change signal = _ at err
    rw [err]
    exact ⟨trivial, nofun⟩

/-- Both postconditions can forget details of a run. -/
theorem Executes.mono {α : Type} {x : EvalM α} {m q post ret ret'} (exec : Executes x m q ret)
    (imp : ∀ a store, q a store → post a store) (impRet : ∀ r store, ret r store → ret' r store) :
    Executes x m post ret' := by
  intro depth writable
  have prior := exec depth writable
  generalize h : x.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, imp a s.store prior.2⟩
  | error sig => exact ⟨Ends.mono impRet prior.1, prior.2⟩

/-- A postcondition can forget details of a successful run. -/
theorem Executes.weaken {α : Type} {x : EvalM α} {m q post ret} (exec : Executes x m q ret)
    (imp : ∀ a store, q a store → post a store) : Executes x m post ret :=
  exec.mono imp fun _ _ h => h

/-- Code that never returns meets every postcondition for a `return`. -/
theorem Executes.noReturn {α : Type} {x : EvalM α} {m post ret} (exec : Executes x m post) :
    Executes x m post ret :=
  exec.mono (fun _ _ h => h) fun _ _ h => h.elim

/-- Charging the nested call's stack levels preserves every postcondition
on the result and store. -/
theorem Executes.nested {α : Type} {x : EvalM α} {m post ret} (levels : Nat)
    (exec : Executes x m post ret) : Executes (nested levels x) m post ret := by
  intro depth writable
  rw [runReadNested]
  split
  · exact ⟨trivial, nofun⟩
  · rename_i enough
    change ¬ depth < levels at enough
    rw [runReadBind]
    have prior := exec (depth - levels) writable
    generalize h : x.solo {m with depth := depth - levels, deferred := []} = res at prior ⊢
    obtain ⟨r, s⟩ := res
    cases r with
    | ok a =>
      obtain ⟨same, ok⟩ := prior
      change (s.depth + levels = depth ∧ s.deferred = [] ∧ Writable s) ∧ post a s.store
      exact ⟨⟨by omega, same.2⟩, ok⟩
    | error sig => exact prior

/-- A computation valid with a fixed charge of stack levels is valid at
the depth left available to its body. -/
theorem Executes.unnested {α : Type} {x : EvalM α} {m post ret} (levels : Nat)
    (exec : Executes (Interp.nested levels x) m post ret) : Executes x m post ret := by
  intro depth writable
  have run := exec (depth + levels) writable
  rw [runReadNested] at run
  simp only [show ¬ depth + levels < levels by omega, ite_false, Nat.add_sub_cancel, runReadBind] at run
  generalize result : x.solo {m with depth, deferred := []} = res at run ⊢
  obtain ⟨signal, state⟩ := res
  cases signal with
  | ok a =>
    change (state.depth + levels = depth + levels ∧ state.deferred = [] ∧ Writable state) ∧ post a state.store at run
    exact ⟨⟨by omega, run.1.2⟩, run.2⟩
  | error sig => exact run

/-- If applying a pure function gives a result meeting the postcondition,
its input meets the pulled-back postcondition. -/
theorem Executes.unmap {α β : Type} {x : EvalM α} {m post ret} (f : α → β)
    (exec : Executes (x >>= fun a => Pure.pure (f a)) m post ret) :
    Executes x m (fun a store => post (f a) store) ret := by
  intro depth writable
  have run := exec depth writable
  rw [runReadBind] at run
  generalize result : x.solo {m with depth, deferred := []} = res at run ⊢
  obtain ⟨signal, state⟩ := res
  cases signal with
  | ok a => exact run
  | error sig => exact run

/-- Running `tryCatch x handler` runs `x`, and `handler` on the signal
that stops it. A handler lets a call of `exit` stop the run. -/
theorem runTryCatch {α : Type} (x : EvalM α) (handler : Signal → EvalM α) (m : Machine)
    (exits : ∀ s, (handler (.error (.exited 0))).solo s = (.error (.error (.exited 0)), s)) :
    (tryCatch x handler).solo m =
      match x.solo m with
      | (.ok a, s) => (.ok a, s)
      | (.error e, s) => (handler e).solo s := by
  change (Pausing.tryCatch x handler m).solo = match (x m).solo with
    | (.ok a, s) => (.ok a, s)
    | (.error e, s) => (handler e s).solo
  unfold Pausing.tryCatch
  cases x m with
  | done | stopped => rfl
  | paused s rest => exact (exits s).symm

/-- An iteration of a loop's body that no `break` or `continue` leaves
goes on to the loop's next test, with what the body meets. -/
theorem Executes.iterate {α : Type} {act : EvalM α} {m post ret} (exec : Executes act m post ret) :
    Executes (Interp.iterate act) m (fun b store => b = true ∧ ∃ a, post a store) ret := by
  intro depth writable
  have prior := exec depth writable
  unfold Interp.iterate
  rw [runReadBind]
  change ExecResult depth _ ret ((tryCatch _ _ : EvalM Bool).solo {m with depth, deferred := []})
  rw [runTryCatch, runReadBind]
  case exits => exact fun _ => rfl
  generalize act.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨prior.1, rfl, a, prior.2⟩
  | error sig =>
    cases sig with
    | exited _ => exact prior.1.elim
    | _ => exact prior

/-- Releasing temporaries when a run raises changes nothing in a run that
raises no error. -/
theorem Executes.releasing {α : Type} {act : EvalM α} {release : EvalM Unit} {m post ret}
    (exec : Executes act m post ret) : Executes (Interp.releasing release act) m post ret := by
  intro depth writable
  unfold Interp.releasing
  rw [runReadBind]
  change ExecResult depth post ret ((tryCatch act _ : EvalM α).solo {m with depth, deferred := []})
  rw [runTryCatch]
  case exits => exact fun _ => rfl
  have prior := exec depth writable
  generalize act.solo {m with depth, deferred := []} = res at prior ⊢
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact prior
  | error sig =>
    cases sig with
    | raised e => exact prior.1.elim
    | _ => exact prior

/-- What ends a value runs, or the value is a struct that stays as it is, whose
end runs nothing. -/
theorem Executes.unlessKept {α : Type} {r : Ref} {v : Value} {m : Machine} {a : α} {next : EvalM α} {post ret}
    (kept : (∃ s fs, v = .struct s fs) → post a m.store) (gone : Executes next m post ret) :
    Executes ((liftM (keepsBytes r v) : EvalM Bool) >>= fun b => if b = true then Pure.pure a else next) m post ret := by
  obtain ⟨b, read, struct⟩ := keepsRead r v m
  refine read.bindExec ?_
  cases b with
  | true => exact Executes.pure (kept (struct rfl))
  | false => exact gone

/-- What destroys the old value of an assigned place runs, or there is no old
value, or it is a struct whose end runs nothing. -/
theorem Executes.unlessKeptOver {α : Type} {r : Ref} {v : Value} {m : Machine} {a : α} {next : EvalM α} {post ret}
    (kept : (∃ s fs, v = .struct s fs) → post a m.store)
    (gone : Executes (if v.empty = true then Pure.pure a else next) m post ret) :
    Executes ((liftM (keepsBytes r v) : EvalM Bool) >>= fun b => if (v.empty || b) = true then Pure.pure a else next)
      m post ret := by
  obtain ⟨b, read, struct⟩ := keepsRead r v m
  refine read.bindExec ?_
  cases b with
  | true => simp only [Bool.or_true, ite_true]; exact Executes.pure (kept (struct rfl))
  | false => simpa only [Bool.or_false] using gone

end MojoGrimoire.Soundness
