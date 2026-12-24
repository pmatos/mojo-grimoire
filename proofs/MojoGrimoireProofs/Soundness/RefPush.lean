import MojoGrimoireProofs.Soundness.ScalarScope

/-!
Binding a reference with `ref r = y`, to a variable `y` that is either no
reference or a reference into a whole variable, keeps the scalar frame,
whether or not `y` holds a value. The reference points into the variable
that `y` is, or that `y` points into: a chain of references resolves to
the variable at its root, which may change where the new reference may
be changed through. The run binds `r` at the place of `y`'s binding,
changes no cell, and adds no cell.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A variable of such a shape is the one place it is, or the variable
its origin names. -/
theorem VarShape.resolve {vars : List VarState} {y : Name} {w : VarState}
    (found : vars.find? (·.name == y) = some w) (shape : VarShape w.access) :
    ∃ z, resolvePlace vars (.var y) = [.var z] := by
  rcases shape with plain | ⟨z, ss, m, access⟩
  · refine ⟨y, Check.RefFacts.resolvePlace_plain fun u seen => ?_⟩
    simp only [splitPlace] at seen
    rw [found] at seen
    cases seen
    rcases plain with h | h | h <;> rw [h] <;> simp
  · exact ⟨z, by rw [Check.RefFacts.resolvePlace_alias (by simpa [splitPlace] using found) access]; rfl⟩

/-- A variable of such a shape may point into no temporary. -/
theorem VarShape.notTemp {a : Access} (shape : VarShape a) : ∀ os ss m, a ≠ .alias os ss m true := by
  intro os ss m eq
  subst eq
  rcases shape with plain | ⟨z, ss, m, same⟩
  · rcases plain with h | h | h <;> cases h
  · cases same

/-- In a frame, a variable of such a shape is bound, and what its binding
points at lies at the variable it resolves to, which is in scope, no
reference, and of its type. -/
theorem ScalarFrame.refOrigin {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env) {y : Name} {w : VarState}
    (found : vars.find? (·.name == y) = some w) (shape : VarShape w.access) :
    ∃ b z wz, env.lookup y = some b ∧ resolvePlace vars (.var y) = [.var z] ∧
      vars.find? (·.name == z) = some wz ∧ (¬ wz.access matches .alias ..) ∧ At env (.var z) b.ref ∧
      wz.ty = w.ty := by
  have name : w.name = y := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == y) found)
  rcases shape with plain | ⟨z, ss, m, access⟩
  · obtain ⟨loc, -, ⟨_, bound⟩, -, -⟩ := frame.cells w (List.mem_of_find?_eq_some found) plain
    rw [name] at bound
    obtain ⟨z, resolved⟩ := VarShape.resolve found (.inl plain)
    have same : z = y := by
      rw [Check.RefFacts.resolvePlace_plain fun u seen => by
        simp only [splitPlace] at seen
        rw [found] at seen
        cases seen
        rcases plain with h | h | h <;> rw [h] <;> simp] at resolved
      cases resolved
      rfl
    subst same
    exact ⟨_, z, w, bound, resolved, found, by rcases plain with h | h | h <;> rw [h] <;> simp, .var bound, rfl⟩
  · obtain ⟨b, bound, o, mem, at_⟩ := frame.refs.origins y w [.var z] ss m found access
    rw [List.mem_singleton.mp mem] at at_
    obtain ⟨wz, root, notAlias⟩ := frame.refs.rooted y w [.var z] ss m false found access (.var z)
      (List.mem_singleton_self _)
    replace root : vars.find? (·.name == z) = some wz := by simpa [splitPlace] using root
    exact ⟨b, z, wz, bound, by rw [Check.RefFacts.resolvePlace_alias (by simpa [splitPlace] using found) access]; rfl,
      root, notAlias, at_, frame.positional.rootTy frame.distinct found access root⟩

/-- Binding a reference into the variable `z`, in scope, no reference, of
the reference's type and one that may change if the reference may be
changed through, at what the binding `by_` points at, which lies at `z`,
keeps the frame. -/
theorem ScalarFrame.pushRef {prog : Program} {store : Array Value} {vars : List VarState} {env : Env}
    (frame : ScalarFrame prog store vars env) {y z : Name} {wz : VarState} {by_ : Binding}
    (bound : (y, by_) ∈ named env) (root : vars.find? (·.name == z) = some wz)
    (plainZ : ¬ wz.access matches .alias ..) (at_ : At env (.var z) by_.ref) {v : VarState} {ss : List Shape} {m : Bool}
    (ty : wz.ty = v.ty) (mutable : m = true → wz.access.canChange = true)
    (fresh : vars.find? (·.name == v.name) = none) (access : v.access = .alias [.var z] ss m false) :
    ScalarFrame prog store (v :: vars) ((v.name, ⟨by_.ref, false, by_.ty, true, none⟩) :: env) := by
  have notIn : v.name ∉ vars.map VarState.name := fun h => by
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp h
    have := List.find?_eq_none.mp fresh u hu
    simp [eq] at this
  have past : ∀ u ∈ vars, ((v.name, (⟨by_.ref, false, by_.ty, true, none⟩ : Binding)) :: env).lookup u.name =
      env.lookup u.name := fun u hu => lookup_cons_ne fun eq => notIn (eq ▸ List.mem_map_of_mem hu)
  have here : ((v.name, (⟨by_.ref, false, by_.ty, true, none⟩ : Binding)) :: env).lookup v.name =
      some ⟨by_.ref, false, by_.ty, true, none⟩ := by simp [List.lookup]
  have notRef : ¬ ScalarAccess v.access := fun h => by rcases h with h | h | h <;> rw [access] at h <;> cases h
  have roots : ∀ os ss m tmp, v.access = .alias os ss m tmp → ∀ o ∈ os,
      ∃ w, vars.find? (·.name == (splitPlace o).1) = some w ∧ ¬ w.access matches .alias .. := by
    intro os ss m tmp h o mem
    rw [access, Access.alias.injEq] at h
    rw [← h.1, List.mem_singleton] at mem
    subst mem
    exact ⟨wz, by simpa [splitPlace] using root, plainZ⟩
  have typed : ∀ y ss m, v.access = .alias [.var y] ss m false → ∀ w,
      vars.find? (·.name == y) = some w → w.ty = v.ty := by
    intro y ss m h w seen
    rw [access, Access.alias.injEq, List.cons.injEq, Place.var.injEq] at h
    rw [← h.1.1, root] at seen
    cases seen
    exact ty
  have changes : ∀ y ss, v.access = .alias [.var y] ss true false → ∀ w,
      vars.find? (·.name == y) = some w → w.access.canChange = true := by
    intro y ss' h w seen
    rw [access, Access.alias.injEq, List.cons.injEq, Place.var.injEq] at h
    rw [← h.1.1, root] at seen
    cases seen
    exact mutable h.2.2.1
  have unmarked : isMark (v.name, (⟨by_.ref, false, by_.ty, true, none⟩ : Binding)) = false := isMark_alias rfl
  refine ⟨by rw [named_cons unmarked]; exact .cons _ frame.names, List.nodup_cons.mpr ⟨notIn, frame.distinct⟩, fun u hu ok => ?_, fun u hu free => ?_,
    fun u hu u' hu' ne a b ha hb pa pb over => ?_,
    frame.refs.push fresh roots fun os ss m h => ?_, .cons roots typed changes frame.positional, fun e he => ?_,
    seen_cons unmarked frame.seen, frame.noDeinit, frame.structs⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact absurd ok notRef
    · rw [past u hu]
      exact frame.cells u hu ok
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, here, ⟨_, _, _, _, access⟩, rfl, rfl⟩
    · obtain ⟨b, seen, ref⟩ := frame.refBindings u hu free
      exact ⟨b, (past u hu).trans seen, ref⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · rw [here] at ha
      cases ha
      cases pa
    rcases List.mem_cons.mp hu' with rfl | hu'
    · rw [here] at hb
      cases hb
      cases pb
    exact frame.apart u hu u' hu' ne a b ((past u hu).symm.trans ha) ((past u' hu').symm.trans hb) pa pb over
  · rw [access, Access.alias.injEq] at h
    exact ⟨.var z, by rw [← h.1]; exact List.mem_singleton_self _, at_⟩
  · rcases mem_named_cons he with rfl | he
    · exact frame.allocated (y, by_) bound
    · exact frame.allocated e he

/-- Binding a fresh reference `x` of `y`'s type to a variable `y` of such
a shape, which may be changed through when `y` may, runs, whether or not
`y` holds a value: it adds `x` in front of the frame, as a reference into
the variable that `y` resolves to, and changes no cell. -/
theorem RunsStmt.refVar {prog : Program} {res : Ty} {vars : List VarState} {x y : Name} {w v : VarState}
    {ss : List Shape} {m : Bool} (name : v.name = x) (ty : v.ty = w.ty) (fresh : vars.find? (·.name == x) = none)
    (found : vars.find? (·.name == y) = some w) (shape : VarShape w.access)
    (access : v.access = .alias (resolvePlace vars (.var y)) ss m false)
    (mutable : m = canChangeIn vars (.var y)) :
    RunsStmt prog res vars (v :: vars) true (.refDecl x (.place (.var y))) := by
  apply RunsStmt.ofExec
  intro fuel env mach _ frame
  obtain ⟨b, z, wz, bound, resolved, root, plainZ, at_, rootTy⟩ := frame.refOrigin found shape
  have changes (hm : m = true) : wz.access.canChange = true := by
    rw [mutable, canChangeIn, splitPlace, found, Option.any_some] at hm
    rcases shape with plain | ⟨z', m', ss', alias⟩
    · rw [Check.RefFacts.resolvePlace_plain fun u seen => by
        simp only [splitPlace] at seen
        rw [found] at seen
        cases seen
        rcases plain with h | h | h <;> rw [h] <;> simp] at resolved
      cases resolved
      rw [found] at root
      cases root
      exact hm
    · rw [Check.RefFacts.resolvePlace_alias (by simpa [splitPlace] using found) alias] at resolved
      cases resolved
      rw [alias, Access.canChange] at hm
      subst hm
      exact frame.positional.rootMutable frame.distinct found alias root
  rw [resolved] at access
  apply ((execRef_var bound prog fuel false x mach).executes).weaken
  rintro _ store ⟨rfl, rfl⟩
  have inEnv : (y, b) ∈ named env := by
    have name : w.name = y := by simpa using List.find?_some found
    exact name ▸ frame.bound (List.mem_of_find?_eq_some found) (name ▸ bound)
  have pushed := frame.pushRef inEnv root plainZ at_ (rootTy.trans ty.symm) changes (name ▸ fresh) access
  rw [name] at pushed
  exact ScopePost.decl pushed (Confined.alias ⟨(y, b), inEnv, rfl⟩)

end MojoGrimoire.Soundness
