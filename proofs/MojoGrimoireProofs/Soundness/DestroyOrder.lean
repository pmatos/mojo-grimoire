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

/-- The runs of `act` on the items of a list, in the order of the list:
the first runs from the machine `m`, each later one from the machine that
the one before it leaves, and `post` holds of the machine that the last
one leaves. -/
def InOrder {α : Type} (act : α → EvalM Unit) : List α → Machine → (Machine → Prop) → Prop
  | [], m, post => post m
  | x :: xs, m, post => RunsAs (act x) m fun _ s => InOrder act xs s post

/-- Acting on the items of a list in turn runs the actions in the order of
the list, each from the machine that the one before it leaves. -/
theorem InOrder.runs {α : Type} {act : α → EvalM Unit} :
    ∀ {xs : List α} {m : Machine} {post : Machine → Prop}, InOrder act xs m post →
      RunsAs (xs.forM act) m fun _ s => post s
  | [], _, _, h => RunsAs.pure h
  | _ :: _, _, _, h => by
    rw [List.forM]
    exact RunsAs.bind h fun _ _ rest => rest.runs

/-- One destruction of the place `r`, which holds `w`, when `w` holds
something or the destruction is unconditional: the place is left holding
what is left of `w` once it is taken (`Value.blank`), and `w` is destroyed
from that machine, which printed nothing more. -/
theorem destroyRefOrder {destroy : Value → EvalM Unit} {m : Machine} {r : Ref} {v v' w : Value}
    {ifPresent : Bool} {post : Unit → Machine → Prop} (slot : m.store[r.loc]? = some v)
    (part : v.get r.path = some w) (set : v.set r.path w.blank = some v')
    (runs : ifPresent = false ∨ w.empty = false)
    (next : RunsAs (destroy w) {m with store := m.store.set! r.loc v'} post) :
    RunsAs (destroyRef r destroy ifPresent) m post := by
  have skip : (ifPresent && w.empty) = false := by rcases runs with h | h <;> simp [h]
  unfold destroyRef
  refine ReadOnly.bindRuns (a := w) (fun depth => .inl (inspectRun (m := {m with depth}) (by
    simp [partAt, slot, part]))) ?_
  simp only [skip, Bool.false_eq_true, ite_false]
  refine RunsAs.bind (q := fun _ s => s = {m with store := m.store.set! r.loc v'}) ?_ fun _ _ eq => eq ▸ next
  intro depth
  rw [writeRun (m := {m with depth}) slot set]
  exact ⟨rfl, rfl⟩

/-- A conditional destruction of a place that holds nothing destroys
nothing and changes nothing. -/
theorem destroyRef_skip {destroy : Value → EvalM Unit} {m : Machine} {r : Ref} {w : Value}
    (part : partAt m.store r = some w) (empty : w.empty = true) :
    ReadOnly (destroyRef r destroy (ifPresent := true)) m () := by
  intro depth
  left
  unfold destroyRef
  rw [runReadBind, inspectRun (m := {m with depth}) part]
  simp only [empty, Bool.and_self, ite_true]
  rfl

/-- One drop of an operation: the place `p` is located, and the value it
holds is taken out and destroyed. -/
def dropPlace (prog : Program) (fuel : Nat) (env : Env) (p : Place) : EvalM Unit := do
  destroyRef (← placeRef prog fuel env p) (destroy prog fuel)

/-- A drop of a place located with no change destroys what the place
holds, from the machine it starts from. -/
theorem dropPlace_located {prog : Program} {fuel : Nat} {env : Env} {p : Place} {r : Ref} {m : Machine}
    {post : Unit → Machine → Prop} (located : ReadOnly (placeRef prog fuel env p) m r)
    (next : RunsAs (destroyRef r (destroy prog fuel)) m post) : RunsAs (dropPlace prog fuel env p) m post :=
  located.bindRuns next

/-- The order of an operation's drops: the places are destroyed in the
order of their list, each from the machine that the one before it
leaves. -/
theorem dropAllOrder {prog : Program} {n : Nat} {env : Env} {ps : List Place} {m : Machine}
    {post : Machine → Prop} (order : InOrder (dropPlace prog n env) ps m post) :
    RunsAs (dropAll prog (n + 1) env ps) m fun _ s => post s := by
  rw [dropAll]
  exact order.runs.nested 1

/-- The destruction of one value that a call made: the temporary passed as
its `i`th argument, with `destroy`, or the hidden variable `p`, with
`drop`. -/
def dropMadeOne (destroy : Value → EvalM Unit) (drop : Place → EvalM Unit) (args : List Arg) :
    Made → EvalM Unit
  | .arg i => match args[i]? with
    | some (.temp r) => destroyRef r destroy
    | _ => pure ()
  | .hidden p => drop p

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

/-- The destruction that a drop statement makes, after the step it takes:
`drop p` drops `p` as an operation does, and `dropIfPresent p` locates `p`
and destroys what it holds, if it holds anything. -/
def dropStmtRun (prog : Program) (fuel : Nat) (env : Env) : Place × Bool → EvalM Unit
  | (p, false) => dropAll prog fuel env [p]
  | (p, true) => do destroyRef (← placeRef prog fuel env p) (destroy prog fuel) (ifPresent := true)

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

/-- The order of what a function still owns when it returns: its owned
variables are destroyed, each only if it holds something, in the reverse
of the order in which the scope `env` lists them, each from the machine
that the one before it leaves. -/
theorem destroyOwnedOrder {prog : Program} {n : Nat} {env : Env} {m : Machine} {post : Machine → Prop}
    (order : InOrder (fun x : Name × Binding => destroyRef x.2.ref (destroy prog n) (ifPresent := true))
      (env.reverse.filter (·.2.owned)) m post) :
    RunsAs (destroyOwned prog (n + 1) env) m fun _ s => post s := by
  rw [destroyOwned]
  refine RunsAs.nested 1 ?_
  have visit := forM_filter (fun x : Name × Binding => destroyRef x.2.ref (destroy prog n) (ifPresent := true))
    (·.2.owned) env.reverse
  exact visit ▸ order.runs

/-- The order of the destruction of a struct with no destructor: once it
is found whole, its fields are destroyed in the order the value holds
them, each from the machine that the one before it leaves. -/
theorem fieldsOrder {prog : Program} {n : Nat} {s : Name} {fs : List (Name × Value)} {sd : StructDecl}
    {m : Machine} {post : Machine → Prop} (found : findStruct prog s = some sd) (noDeinit : sd.deinit = none)
    (built : (Value.struct s fs).initialized = true)
    (order : InOrder (fun x : Name × Value => destroy prog n x.2) fs m post) :
    RunsAs (destroy prog (n + 1) (.struct s fs)) m fun _ t => post t := by
  simp only [destroy, initialized_present built, Bool.false_eq_true, ite_false]
  refine RunsAs.nested 3 ?_
  simp only [built, found, noDeinit]
  exact order.runs

/-- A complete value of a struct with no destructor holds its fields in
the order of their declaration, and destroying it destroys them in that
order, each from the machine that the one before it leaves. -/
theorem declaredFieldsOrder {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s : Name}
    {sd : StructDecl} {v : Value} (whole : W (.struct s) v) (found : findStruct prog s = some sd)
    (noDeinit : sd.deinit = none) :
    ∃ fs, v = .struct s fs ∧ fs.map Prod.fst = sd.fields.map Prod.fst ∧
      ∀ (n : Nat) (m : Machine) (post : Machine → Prop),
        InOrder (fun x : Name × Value => destroy prog n x.2) fs m post →
          RunsAs (destroy prog (n + 1) v) m fun _ t => post t := by
  obtain ⟨fs, rfl⟩ := rel.struct whole
  obtain ⟨-, sd', found', names, -⟩ := rel.fields whole
  rw [found] at found'
  cases found'
  exact ⟨fs, rfl, names, fun _ _ _ order => fieldsOrder found noDeinit (rel.initialized whole) order⟩

end MojoGrimoire.Soundness
