import MojoGrimoireProofs.Soundness.InitializerWrite

/-!
Field writes through a borrowed struct. The borrow can name a part of a
cell, with no typing or initialization premise on the rest of that cell.
Splitting the write at the borrow gives the exact update seen through it.
`StructEffect` turns this update into an overwrite of the caller's store.
Assignment keeps the effects of the right-hand side
separate, since it can itself update the borrowed value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Writing below a part is equivalent to replacing that part by the
result of the inner write. The outer path can include list elements. -/
theorem Value.set_append {v part w next : Value} {path rest : List Step}
    (get : v.get path = some part) (set : part.set rest w = some next) :
    v.set (path ++ rest) w = v.set path next := by
  induction path generalizing v with
  | nil =>
    obtain rfl : v = part := Option.some.inj get
    exact set
  | cons step path ih =>
    cases step <;> cases v <;> try rfl
    all_goals
      obtain ⟨old, found, sub⟩ := Option.bind_eq_some_iff.mp get
      simp [Value.set, found, ih sub]

variable {prog : Program} {s : Name} {path : Path} {t : Ty} {v w : Value} {m : Machine} {base : Ref}

/-- A whole value has no pending parts. Filling a declared field with a
whole value leaves no pending parts, so the result is whole too. -/
theorem WholeValue.setField (before : WholeValue prog (.struct s) v) (ok : checkProgram prog = .ok ())
    (declared : FieldPath prog (.struct s) (path.map Step.field) t) (whole : WholeValue prog t w) :
    ∃ next, v.set (path.map Step.field) w = some next ∧ WholeValue prog (.struct s) next := by
  obtain ⟨next, set, typed⟩ :=
    InitializerValue.setField declared (acceptedFieldsDistinct ok) before.initializerValue whole
  have ready : ReceiverPathReady prog (.struct s) [] v :=
    ⟨before.initializerValue, fun _ missing => (initializedPath_not_blank _ _ before.initialized missing).elim⟩
  have done : ReceiverPathReady prog (.struct s) [] next := ready.set set typed whole
  exact ⟨next, set, done.whole ok⟩

/-- The borrowed value is updated at the relative field path. The
absolute reference sees the replacement, and disjoint parts stay put. -/
structure FieldWrite (prog : Program) (s : Name) (base : Ref) (path : Path) (w : Value)
    (before after : Array Value) : Prop where
  target : ∃ t, FieldPath prog (.struct s) (path.map Step.field) t ∧ WholeValue prog t w
  run : ∀ output depth, (writeRef ⟨base.loc, base.path ++ path.map Step.field⟩ w).run
    ⟨before, output, depth⟩ = (.ok (), ⟨after, output, depth⟩)
  written : partAt after ⟨base.loc, base.path ++ path.map Step.field⟩ = some w
  updated : ∃ v next, partAt before base = some v ∧ v.set (path.map Step.field) w = some next ∧
    partAt after base = some next ∧ WholeValue prog (.struct s) next
  root : StructRoot after base
  spares : Spares [⟨base.loc, base.path ++ path.map Step.field⟩] before after

/-- A write through a struct borrow succeeds at every stack depth. Only
the borrow needs a whole value, even when it is below the cell root. -/
theorem WholeValue.writeField {prior : Array Value} (before : WholeValue prog (.struct s) v)
    (ok : checkProgram prog = .ok ())
    (root : StructRoot prior base) (held : partAt prior base = some v)
    (declared : FieldPath prog (.struct s) (path.map Step.field) t) (whole : WholeValue prog t w) :
    ∃ store, FieldWrite prog s base path w prior store := by
  let r : Ref := ⟨base.loc, base.path ++ path.map Step.field⟩
  obtain ⟨name, fields, slot⟩ := root
  have get : (Value.struct name fields).get base.path = some v := by
    simpa only [partAt, slot, Option.bind_some] using held
  obtain ⟨next, set, typed⟩ := before.setField ok declared whole
  obtain ⟨cell, replace⟩ := set_of_get next base.path get (by rintro rfl; cases before.initialized)
  have update : (Value.struct name fields).set r.path w = some cell :=
    (Value.set_append get set).trans replace
  let store := prior.set! base.loc cell
  have run : ∀ output depth, (writeRef r w).run ⟨prior, output, depth⟩ = (.ok (), ⟨store, output, depth⟩) :=
    fun output depth => writeRun (r := r) (m := ⟨prior, output, depth⟩) slot update
  obtain ⟨old, read, full⟩ := before.get declared
  have part : partAt prior r = some old := by simp [partAt, r, slot, Value.get_append, get, read]
  have result := (writePart (m := ⟨prior, #[], 0⟩) part (by rintro rfl; cases full.initialized) w) 0
  erw [run #[] 0] at result
  have now : store[base.loc]? = some cell := by simp [store, partAt_lt held]
  have borrow : partAt store base = some next := by simp [partAt, now, get_set _ _ replace]
  refine ⟨store, ⟨t, declared, whole⟩, run, result.2.1, ⟨v, next, held, set, borrow, typed⟩, ?_, result.2.2⟩
  cases h : base.path with
  | nil => exact StructRoot.ofRoot h borrow typed
  | cons step tail =>
    rw [h] at replace
    cases step <;> simp only [Value.set, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, reduceCtorEq] at replace
    obtain ⟨_, _, _, _, rfl⟩ := replace
    exact ⟨_, _, now⟩

/-- A caller that lends a field of a whole struct sees the same write
at a longer path. Its own borrow therefore stays whole. -/
theorem FieldWrite.enclosing {outer : Name} {fields : Path} {prior after : Array Value}
    (effect : FieldWrite prog s ⟨base.loc, base.path ++ fields.map Step.field⟩ path w prior after)
    (ok : checkProgram prog = .ok ()) (root : StructRoot prior base) (held : partAt prior base = some v)
    (before : WholeValue prog (.struct outer) v)
    (declared : FieldPath prog (.struct outer) (fields.map Step.field) (.struct s)) :
    FieldWrite prog outer base (fields ++ path) w prior after := by
  obtain ⟨t, inner, whole⟩ := effect.target
  have full : FieldPath prog (.struct outer) ((fields ++ path).map Step.field) t := by
    rw [List.map_append]
    exact declared.append inner
  obtain ⟨store, update⟩ := before.writeField ok root held full whole
  have same := update.run #[] 0
  have run := effect.run #[] 0
  simp only [List.map_append, List.append_assoc] at same run
  rw [run] at same
  cases same
  exact update

/-- Assignment to a variable or a field through a direct binding.
The right-hand side runs first. The resulting store must contain a
whole old value at the absolute destination and admit the write.
The old value is then destroyed without further effects. -/
theorem assignWholePart {env : Env} {x : Name} {p : Place} {e : Expr} {fuel : Nat}
    {steps : List Step} {ty : Ty} {Q : Array Value → Prop}
    (noDeinit : NoDeinit prog) (lookup : env.lookup x = some ⟨base, false, ty, false⟩)
    (path : fieldSteps p = some (x, steps))
    (value : ∀ n < fuel, Executes (evalExpr prog n env e) m (fun w store =>
      let r : Ref := ⟨base.loc, base.path ++ steps⟩
      (∃ old, partAt store r = some old ∧ WholeValue prog t old) ∧
      ∀ output depth, Executes (writeRef r w.narrow) ⟨store, output, depth⟩ (fun _ => Q)))
    (refs : Bool) :
    Executes (execStmt prog fuel refs env (.assign p e)) m (fun result store =>
      result = env ∧ Q store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have ordinary : Interp.intElem prog env p = none := by
      cases p <;> first | rfl | simp [fieldSteps] at path
    rw [execStmt]
    apply Executes.nested 1
    simp only [assignTo, (splitPlace_fields path).1, lookup, Bool.false_eq_true, ite_false,
      ordinary, fixIndices_fields _ _ path, locatedDrops_self, pure_bind, bind_assoc]
    apply (value n (Nat.lt_succ_self n)).bind
    rintro w mid ⟨⟨old, held, full⟩, write⟩
    obtain ⟨cell, slot, get⟩ := Option.bind_eq_some_iff.mp held
    apply (placeRef_fields (prog := prog) lookup mid p _ n path).bindExec
    apply (inspectPart (m := mid) (r := ⟨base.loc, base.path ++ steps⟩) slot get).bindExec
    apply (write mid.output mid.depth).bind
    intro _ state post
    simp only [full.notEmpty]
    exact (destroyWhole noDeinit full n state).bindExec (Executes.pure ⟨rfl, post⟩)

/-- Assigning through a borrowed struct uses the part left by the
right-hand side. Its postcondition `Q` is available alongside the effect
of the final write. Destroying the old whole value changes no cell in
a program without destructors. -/
theorem assignStructField {env : Env} {x : Name} {p : Place} {e : Expr} {fuel : Nat}
    {Q : Value → Array Value → Prop} (ok : checkProgram prog = .ok ()) (noDeinit : NoDeinit prog)
    (lookup : env.lookup x = some ⟨base, false, .struct s, false⟩)
    (steps : fieldSteps p = some (x, path.map Step.field))
    (declared : FieldPath prog (.struct s) (path.map Step.field) t)
    (value : ∀ n < fuel, Executes (evalExpr prog n env e) m (fun w store =>
      Q w store ∧ WholeValue prog t w ∧ StructRoot store base ∧
        ∃ v, partAt store base = some v ∧ WholeValue prog (.struct s) v))
    (refs : Bool) :
    Executes (execStmt prog fuel refs env (.assign p e)) m (fun result store =>
      result = env ∧ ∃ w mid, Q w mid ∧ FieldWrite prog s base path w.narrow mid store) := by
  refine assignWholePart (t := t) noDeinit lookup steps ?_ refs
  intro n lt
  refine (value n lt).weaken ?_
  rintro w mid ⟨post, whole, root, v, held, before⟩
  obtain ⟨cell, slot, get⟩ := Option.bind_eq_some_iff.mp held
  obtain ⟨old, part, full⟩ := before.get declared
  refine ⟨⟨old, by simp [partAt, slot, Value.get_append, get, part], full⟩, ?_⟩
  obtain ⟨store, effect⟩ := before.writeField ok root held declared whole.narrow
  intro output depth k
  rw [effect.run]
  exact ⟨rfl, w, mid, post, effect⟩

end MojoGrimoire.Soundness
