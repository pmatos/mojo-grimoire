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
theorem Value.put_append {v part w next : Value} {path rest : List Step}
    (get : v.part path = some part) (set : part.put rest w = some next) :
    v.put (path ++ rest) w = v.put path next := by
  induction path generalizing v with
  | nil =>
    obtain rfl : v = part := Option.some.inj get
    exact set
  | cons step path ih =>
    cases step with
    | listLength _ | bytes _ => rfl
    | _ =>
      cases v <;> try rfl
      all_goals
        obtain ⟨old, found, sub⟩ := Option.bind_eq_some_iff.mp get
        simp [Value.put, found, ih sub]

variable {prog : Program} {s : Name} {path : Path} {t : Ty} {v w : Value} {m : Machine} {base : Ref}

/-- A machine that has done nothing yet, with the cells `store`. -/
def freshMachine (store : Array Value) : Machine := ⟨store, #[], 0, .pure [], none, [], none, {}⟩

/-- The assignment of `e` to `p` runs as written: it is no copy that
elaboration leaves out, and it takes no value out of a place. -/
structure OrdinaryAssign (p : Place) (e : Expr) : Prop where
  made : (Stmt.assign p e).unmade? = none
  takes : takesValue e = false

/-- The borrowed value is updated at the relative field path. The
absolute reference sees the replacement, and disjoint parts stay put. -/
structure FieldWrite (prog : Program) (s : Name) (base : Ref) (path : Path) (w : Value)
    (before after : Array Value) : Prop where
  target : ∃ t, FieldPath prog (.struct s) (path.map Step.field) t ∧ WholeValue prog t w
  run : ∀ m : Machine, m.store = before → (writeRef ⟨base.loc, base.path ++ path.map Step.field⟩ w).run m =
    (.ok (), {m with store := after})
  written : partAt after ⟨base.loc, base.path ++ path.map Step.field⟩ = some w
  updated : ∃ v next, partAt before base = some v ∧ v.put (path.map Step.field) w = some next ∧
    partAt after base = some next ∧ WholeValue prog (.struct s) next
  root : StructRoot after base
  spares : Spares [⟨base.loc, base.path ++ path.map Step.field⟩] before after

end MojoGrimoire.Soundness
