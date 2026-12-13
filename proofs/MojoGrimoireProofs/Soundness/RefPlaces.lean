import MojoGrimoireProofs.Soundness.ReadOnly
import MojoGrimoireProofs.Check.RefFacts

/-!
The references that a run makes, seen from the places of the program. A
place locates the reference of its variable, followed by a step for each
of its fields, and for each index a step to an element or none: the one
element of an `Int` is the `Int` itself. `At` says this, up to the values
of the indices and to which indices take a step, which depends on the
values in the store. It holds of every reference that locating a place
gives, at any fuel and from any machine, whatever its indices run.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Check.RefFacts

/-- The reference `r` lies at the place `p` of the variables `env`, up to
the values of the indices of `p`: it starts from the reference that the
variable of `p` is bound to, and takes a step to each field. Each index
takes a step to an element, or none, which an index into an `Int`, its own
one element, takes at run time. `At` does not say which, since that
depends on the store. `q^` is the place `q`. -/
inductive At (env : Env) : Place → Ref → Prop where
  | var {x b} (found : env.lookup x = some b) : At env (.var x) b.ref
  | field {q r} (f : Name) (base : At env q r) : At env (.field q f) {r with path := r.path ++ [.field f]}
  | elem {q r} (i : Expr) (j : Nat) (base : At env q r) :
      At env (.index q i) {r with path := r.path ++ [.elem j]}
  | int {q r} (i : Expr) (base : At env q r) : At env (.index q i) r
  | transferred {q r} (base : At env q r) : At env (.transferred q) r

/-- What lies at a place depends only on the binding of its variable. -/
theorem At.congr {env other : Env} {p : Place} {r : Ref} (h : At env p r)
    (same : other.lookup (splitPlace p).1 = env.lookup (splitPlace p).1) : At other p r := by
  induction h with
  | var found => exact .var (same.trans found)
  | field f _ ih => rw [MojoGrimoire.Check.RefFacts.splitPlace_field] at same; exact .field f (ih same)
  | elem i j _ ih => rw [splitPlace_index] at same; exact .elem i j (ih same)
  | int i _ ih => rw [splitPlace_index] at same; exact .int i (ih same)
  | transferred _ ih => rw [splitPlace_transferred] at same; exact .transferred (ih same)

/-- When the variable of `p` is bound to a reference at the place `o`, what
lies at `p` lies at `p` rebased onto `o`. -/
theorem At.rebase {env : Env} {p o : Place} {r : Ref} {b : Binding} (h : At env p r)
    (found : env.lookup (splitPlace p).1 = some b) (origin : At env o b.ref) : At env (rebase o p) r := by
  induction h with
  | var here => cases here.symm.trans found; rw [rebase_var]; exact origin
  | field f _ ih => rw [MojoGrimoire.Check.RefFacts.splitPlace_field] at found; rw [rebase_field]; exact .field f (ih found)
  | elem i j _ ih => rw [splitPlace_index] at found; rw [rebase_index]; exact .elem i j (ih found)
  | int i _ ih => rw [splitPlace_index] at found; rw [rebase_index]; exact .int i (ih found)
  | transferred _ ih =>
    rw [splitPlace_transferred] at found; rw [rebase_transferred]; exact .transferred (ih found)

/-- A run of two steps that succeeds, succeeds in the first and goes on
from the machine it leaves. -/
theorem runBind_ok {α β : Type} {x : EvalM α} {f : α → EvalM β} {m m' : Machine} {b : β}
    (ok : (x >>= f).run m = (.ok b, m')) : ∃ a s, x.run m = (.ok a, s) ∧ (f a).run s = (.ok b, m') := by
  rw [runReadBind] at ok
  generalize h : x.run m = res at ok
  obtain ⟨r, s⟩ := res
  cases r with
  | ok a => exact ⟨a, s, rfl, ok⟩
  | error e => cases ok

/-- A run that takes stack levels and succeeds gives what the run inside
gives. -/
theorem runNested_ok {α : Type} {x : EvalM α} {d : Nat} {m m' : Machine} {a : α}
    (ok : (nested d x).run m = (.ok a, m')) : ∃ s s', x.run s = (.ok a, s') := by
  rw [runReadNested] at ok
  split at ok
  · cases ok
  · obtain ⟨b, s, inner, release⟩ := runBind_ok ok
    cases release
    exact ⟨_, s, inner⟩

/-- Every reference that locating a place gives lies at the place. -/
theorem placeRef_at {prog : Program} {env : Env} : ∀ (fuel : Nat) (p : Place) {m m' : Machine} {r : Ref},
    (placeRef prog fuel env p).run m = (.ok r, m') → At env p r
  | 0, _, _, _, _, ok => by simp only [placeRef] at ok; cases ok
  | n + 1, p, m, m', r, ok => by
    simp only [placeRef] at ok
    obtain ⟨s, s', ok⟩ := runNested_ok ok
    cases p with
    | var x =>
      cases found : env.lookup x with
      | none => simp only [lookupVar, found] at ok; cases ok
      | some b => simp only [lookupVar, found] at ok; cases ok; exact .var found
    | field q f =>
      obtain ⟨base, t, inner, last⟩ := runBind_ok ok
      cases last
      exact .field f (placeRef_at n q inner)
    | transferred q => exact .transferred (placeRef_at n q ok)
    | index q i =>
      obtain ⟨base, t, inner, rest⟩ := runBind_ok ok
      have here := placeRef_at n q inner
      obtain ⟨v, t1, _, rest⟩ := runBind_ok rest
      obtain ⟨k, t2, _, rest⟩ := runBind_ok rest
      obtain ⟨w, t3, _, rest⟩ := runBind_ok rest
      cases w with
      | list es =>
        obtain ⟨j, t4, _, last⟩ := runBind_ok rest
        cases last
        exact .elem i j here
      | int z =>
        obtain ⟨_, t4, _, last⟩ := runBind_ok rest
        cases last
        exact .int i here
      | _ => cases rest

end MojoGrimoire.Soundness
