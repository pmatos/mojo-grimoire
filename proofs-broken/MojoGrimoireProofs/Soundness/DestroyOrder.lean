import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.Destructor

/-!
The order of destruction, stated over the machines that the destructions
leave: the store and the lines printed, so that the order shows in what
destructors print as well as in what they write. Each way of destroying
several values destroys them one at a time, in the order of its list, each
from the machine that the one before it leaves (`InOrder`): the drops of an
operation (`dropAll`); what a call made, the last made first, once the
temporaries of the elements of `Int`s passed `mut` are written back
(`dropMade`); the drop statements of a block, each before the statements
that follow it; and the owned variables that a function still holds when
it returns (`destroyOwned`), in the reverse of the order in which its scope
lists them. A struct with no destructor destroys its fields in the order of
their declaration. One destruction takes the value out of its place first,
so the destructor runs from a machine in which the place holds nothing.
Since `RunsAs` describes no run that returns, a block is described up to
its first statement after the drops, by any description of the rest. Which
places these lists hold, and so the order in which values that die
together die, is a fact about elaboration (#35, step 8b).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The order of the destruction of what a call made: the temporaries of
the elements of `Int`s passed `mut` are written back first; then the
values the call made are destroyed, the last made first, each from the
machine that the one before it leaves. -/
theorem dropMadeOrder {destroy : Value → EvalM Unit} {drop : Place → EvalM Unit} {args : List Arg}
    {made : List Made} {m : Machine} {post : Machine → Prop}
    (order : RunsAs (writeBacks args) m fun _ s => InOrder (dropMadeOne destroy drop args) made.reverse s post) :
    RunsAs (dropMade destroy drop args made) m fun _ s => post s := by
  unfold dropMade
  split
  · exact RunsAs.pure (order m.depth).2
  · exact RunsAs.bind order fun _ _ h => h.runs

/-- When no argument of a call is the temporary of an element of an `Int`,
what the call made is destroyed, the last made first, each from the
machine that the one before it leaves. -/
theorem dropMadeOrder_noBack {destroy : Value → EvalM Unit} {drop : Place → EvalM Unit} {args : List Arg}
    {made : List Made} {m : Machine} {post : Machine → Prop} (noBack : ∀ a ∈ args, ∀ b r, a ≠ .tempBack b r)
    (order : InOrder (dropMadeOne destroy drop args) made.reverse m post) :
    RunsAs (dropMade destroy drop args made) m fun _ s => post s := by
  rw [dropMade_eq destroy drop args made noBack]
  exact order.runs

/-- The order of a drop statement in a block: its destruction runs from
the machine the block starts from, and the rest of the block runs from the
machine it leaves, with the same variables in scope. -/
theorem dropStmtOrder {prog : Program} {n : Nat} {refs : Bool} {env : Env} {s : Stmt} {d : Place × Bool}
    {rest : List Stmt} {m : Machine} {Q : Machine → Prop} {post : Env → Machine → Prop}
    (drop : dropOf s = some d) (first : RunsAs (dropStmtRun prog n env d) m fun _ t => Q t)
    (later : ∀ t, Q t → RunsAs (execBlock prog (n + 1) refs env rest) t post) :
    RunsAs (execBlock prog (n + 2) refs env (s :: rest)) m post := by
  rw [execBlock]
  refine RunsAs.bind (q := fun env' t => env' = env ∧ Q t) ?_ fun _ t ⟨eq, h⟩ => eq ▸ later t h
  obtain ⟨p, ifPresent⟩ := d
  cases s <;> simp only [dropOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at drop
  case drop q =>
    obtain ⟨rfl, rfl⟩ := drop
    rw [execStmt]
    exact RunsAs.nested 1 (first.bind fun _ t h => RunsAs.pure ⟨rfl, h⟩)
  case dropIfPresent q =>
    obtain ⟨rfl, rfl⟩ := drop
    rw [execStmt, ← bind_assoc]
    exact RunsAs.nested 1 (first.bind fun _ t h => RunsAs.pure ⟨rfl, h⟩)

/-- The order of the destruction of a struct with no destructor: once it
is found whole, its fields are destroyed in the order the value holds
them, each from the machine that the one before it leaves. -/
theorem fieldsOrder {prog : Program} {n : Nat} {s : Name} {fs : List (Name × Value)} {sd : StructDecl}
    {m : Machine} {post : Machine → Prop} (found : Check.Declares prog s sd) (noDeinit : sd.deinit = none)
    (built : (Value.struct s fs).initialized = true)
    (order : InOrder (fun x : Name × Value => unless x.2.empty do destroy prog n x.2) fs m post) :
    RunsAs (destroy prog (n + 1) (.struct s fs)) m fun _ t => post t := by
  simp only [destroy, initialized_present built, Bool.false_eq_true, ite_false]
  refine RunsAs.nested 3 ?_
  simp only [built, Check.dataStruct_found found.found, noDeinit, Bool.true_or, ite_true]
  exact order.runs

/-- A complete value of a struct with no destructor holds its fields in
the order of their declaration, and destroying it destroys them in that
order, each from the machine that the one before it leaves. -/
theorem declaredFieldsOrder {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s : Name}
    {sd : StructDecl} {v : Value} (whole : W (.struct s) v) (found : Check.Declares prog s sd)
    (noDeinit : sd.deinit = none) :
    ∃ fs, v = .struct s fs ∧ fs.map Prod.fst = sd.fields.map Prod.fst ∧
      ∀ (n : Nat) (m : Machine) (post : Machine → Prop),
        InOrder (fun x : Name × Value => unless x.2.empty do destroy prog n x.2) fs m post →
          RunsAs (destroy prog (n + 1) v) m fun _ t => post t := by
  obtain ⟨fs, rfl⟩ := rel.struct whole
  obtain ⟨-, sd', found', names, -⟩ := rel.fields whole
  cases found.unique found'
  exact ⟨fs, rfl, names, fun _ _ _ order => fieldsOrder found noDeinit (rel.initialized whole) order⟩

end MojoGrimoire.Soundness
