import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.DestroyOrder

/-!
Consequences of the order theorems of `MojoGrimoire.Soundness.DestroyOrder`,
derived by proof: two places that an operation drops, whose destructions
each print a line, print them in the order of the drops; a struct with no
destructor prints the lines of its fields' destructions in the order of
the fields, which is their declared order for a complete value; the line
of the value a call made last comes first; drop statements print in the
order of the block; and what a function owns when it returns is destroyed
in its order, an empty variable skipped. A drop empties its place before
the destruction runs. Two
programs whose destructors print show these orders as the reference
compiler prints them.
-/

namespace MojoGrimoireTest.Soundness.DestroyOrder

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

/-- An operation that drops `p` and then `q` prints the line of `p`'s
destruction before that of `q`'s. -/
example {prog : Program} {env : Env} {p q : Place} {n : Nat} {m : Machine} {lp lq : String}
    (first : RunsAs (dropPlace prog n env p) m fun _ s => s.output = m.output.push lp)
    (second : ∀ s : Machine, RunsAs (dropPlace prog n env q) s fun _ t => t.output = s.output.push lq) :
    RunsAs (dropAll prog (n + 1) env [p, q]) m fun _ t => t.output = (m.output.push lp).push lq :=
  dropAllOrder (first.weaken fun _ s h => (second s).weaken fun _ t h' => by
    show t.output = (m.output.push lp).push lq
    rw [h', h])

/-- A struct with no destructor and two fields prints the line of its
first field's destruction before that of its second's. -/
example {prog : Program} {s : Name} {sd : StructDecl} {a b : Name} {va vb : Value} {n : Nat} {m : Machine}
    {la lb : String} (found : findStruct prog s = some sd) (noDeinit : sd.deinit = none)
    (built : (Value.struct s [(a, va), (b, vb)]).initialized = true)
    (first : RunsAs (destroy prog n va) m fun _ t => t.output = m.output.push la)
    (second : ∀ t : Machine, RunsAs (destroy prog n vb) t fun _ u => u.output = t.output.push lb) :
    RunsAs (destroy prog (n + 1) (.struct s [(a, va), (b, vb)])) m fun _ u =>
      u.output = (m.output.push la).push lb :=
  fieldsOrder found noDeinit built (first.weaken fun _ t h => (second t).weaken fun _ u h' => by
    show u.output = (m.output.push la).push lb
    rw [h', h])

/-- A call that made two temporaries, the arguments `0` and `1`, destroys
the second first: its line comes before that of the first. -/
example {r0 r1 : Ref} {m : Machine} {destroy : Value → EvalM Unit} {drop : Place → EvalM Unit}
    {l0 l1 : String}
    (second : RunsAs (destroyRef r1 destroy) m fun _ s => s.output = m.output.push l1)
    (first : ∀ s : Machine, RunsAs (destroyRef r0 destroy) s fun _ t => t.output = s.output.push l0) :
    RunsAs (dropMade destroy drop [.temp r0, .temp r1] [.arg 0, .arg 1]) m fun _ t =>
      t.output = (m.output.push l1).push l0 :=
  dropMadeOrder_noBack (by simp) (second.weaken fun _ s h => (first s).weaken fun _ t h' => by
    show t.output = (m.output.push l1).push l0
    rw [h', h])

/-- Dropping the variable `x`, whose cell holds the value `w`, empties the
cell first and then runs `w`'s destruction from there. -/
example {prog : Program} {env : Env} {x : Name} {b : Binding} {n : Nat} {m : Machine} {v v' w : Value}
    {post : Machine → Prop} (name : env.lookup x = some b) (slot : m.store[b.ref.loc]? = some v)
    (part : v.get b.ref.path = some w) (set : v.set b.ref.path w.blank = some v')
    (destroyed : RunsAs (destroy prog n w) {m with store := m.store.set! b.ref.loc v'} fun _ s => post s) :
    RunsAs (dropAll prog (n + 1) env [.var x]) m fun _ s => post s :=
  dropAllOrder (dropPlace_located (readVariableRef name prog n m)
    (destroyRefOrder slot part set (.inl rfl) destroyed))

/-- A block that starts with `drop p` and `dropIfPresent q` prints the line
of `p`'s destruction before that of `q`'s, and keeps its variables. -/
example {prog : Program} {refs : Bool} {env : Env} {p q : Place} {n : Nat} {m : Machine} {lp lq : String}
    (first : RunsAs (dropStmtRun prog (n + 1) env (p, false)) m fun _ s => s.output = m.output.push lp)
    (second : ∀ s : Machine, RunsAs (dropStmtRun prog n env (q, true)) s fun _ t => t.output = s.output.push lq) :
    RunsAs (execBlock prog (n + 3) refs env [.drop p, .dropIfPresent q]) m fun env' t =>
      env' = env ∧ t.output = (m.output.push lp).push lq :=
  dropStmtOrder rfl first fun s hs => dropStmtOrder rfl (second s) fun t ht => by
    rw [execBlock]
    exact RunsAs.pure ⟨rfl, by rw [ht, hs]⟩

/-- A function that returns owning `x`, then `y`, in its scope's list
`[y, x]`, where `x` holds a value and `y` holds nothing, destroys `x`'s
value and then skips `y`: it prints only the lines of `x`'s destruction. -/
example {prog : Program} {n : Nat} {m : Machine} {x y : Name} {rx ry : Ref} {tx ty : Ty} {v v' w u : Value}
    {lx : String} (slot : m.store[rx.loc]? = some v) (part : v.get rx.path = some w)
    (set : v.set rx.path w.blank = some v') (present : w.empty = false) (empty : u.empty = true)
    (destroyed : RunsAs (destroy prog n w) {m with store := m.store.set! rx.loc v'} fun _ s =>
      s.output = m.output.push lx ∧ partAt s.store ry = some u) :
    RunsAs (destroyOwned prog (n + 1) [(y, ⟨ry, true, ty, false⟩), (x, ⟨rx, true, tx, false⟩)]) m fun _ s =>
      s.output = m.output.push lx :=
  destroyOwnedOrder (destroyRefOrder slot part set (.inr present) (destroyed.weaken fun _ s ⟨out, held⟩ =>
    (destroyRef_skip held empty).runs.weaken fun _ t ⟨_, same⟩ => by
      show t.output = m.output.push lx
      rw [same, out]))

/-- A call that wrote back nothing and made one temporary destroys it from
the machine the write-backs leave. -/
example {r : Ref} {m : Machine} {destroy : Value → EvalM Unit} {drop : Place → EvalM Unit}
    {post : Machine → Prop} (destroyed : RunsAs (destroyRef r destroy) m fun _ s => post s) :
    RunsAs (dropMade destroy drop [.temp r] [.arg 0]) m fun _ s => post s :=
  dropMadeOrder (RunsAs.pure destroyed)

/-- A complete value of a struct with no destructor whose two declared
fields are `a` and `b` holds them in that order, and its destruction runs
that of `a`'s value before that of `b`'s. -/
example {prog : Program} {W : Ty → Value → Prop} (rel : Wholes prog W) {s a b : Name} {ta tb : Ty}
    {sd : StructDecl} {v : Value} (whole : W (.struct s) v) (found : findStruct prog s = some sd)
    (noDeinit : sd.deinit = none) (fields : sd.fields = [(a, ta), (b, tb)]) :
    ∃ va vb, v = .struct s [(a, va), (b, vb)] ∧ ∀ (n : Nat) (m : Machine) (post : Machine → Prop),
      RunsAs (destroy prog n va) m (fun _ t => RunsAs (destroy prog n vb) t fun _ u => post u) →
        RunsAs (destroy prog (n + 1) v) m fun _ u => post u := by
  obtain ⟨fs, rfl, names, order⟩ := declaredFieldsOrder rel whole found noDeinit
  rw [fields] at names
  match fs, names with
  | [(_, va), (_, vb)], rfl => exact ⟨va, vb, rfl, fun n m post h => order n m post h⟩

private def parameters : String :=
  "@fieldwise_init\nstruct D(Movable):\n    var id: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"drop\", self.id)\n\n\n" ++
  "def three(a: D, b: D, c: D) -> Int:\n    return a.id + b.id + c.id\n\n\n" ++
  "def params(var p: D, var q: D):\n    var l = D(7)\n    print(three(p, q, l))\n\n\n" ++
  "def main():\n    params(D(5), D(6))\n"

/- The values whose last use is `three(p, q, l)` die once the call
returns and before its value is printed: the parameters `q` then `p`,
which the call drops first, then the local `l`, which it drops after what
it made. Each list of drops runs in its order, as the reference compiler
prints them. -/
#guard (parse parameters).toOption.map (MojoGrimoire.Interp.run · 100) ==
  some (.finished ["drop 6", "drop 5", "drop 7", "18"])

private def fieldsAndTemporaries : String :=
  "@fieldwise_init\nstruct D(Movable):\n    var id: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"drop\", self.id)\n\n\n" ++
  "@fieldwise_init\nstruct Triple(Movable):\n    var a: D\n    var b: D\n    var c: D\n\n\n" ++
  "def sum3(a: D, b: D, c: D) -> Int:\n    return a.id + b.id + c.id\n\n\n" ++
  "def main():\n    var t = Triple(D(1), D(2), D(3))\n    print(\"made\", t.c.id)\n" ++
  "    print(sum3(D(10), D(11), D(12)))\n"

/- A `Triple`, which has no destructor, dropped by a statement after its
last use, destroys its fields in the order of their declaration, and the
temporaries of a call die the last made first, as the reference compiler
prints them. -/
#guard (parse fieldsAndTemporaries).toOption.map (MojoGrimoire.Interp.run · 100) ==
  some (.finished ["made 3", "drop 1", "drop 2", "drop 3", "drop 12", "drop 11", "drop 10", "33"])

end MojoGrimoireTest.Soundness.DestroyOrder
