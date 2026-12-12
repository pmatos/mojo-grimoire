import MojoGrimoire.Soundness.InitializerFrame
import MojoGrimoire.Soundness.RefWrite
import MojoGrimoire.Soundness.ScalarLocals

/-!
Scalar assignments during construction. The store can grow while the
assigned expression runs, and its effects may include an earlier write
to the same parameter. The old value to destroy is the one present
after evaluating the expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {ps : List Param} {rest : Env} {store new : Array Value}

/-- Overwriting scalar parameters keeps every parameter at a complete
value of its type, including a borrowed field in a struct cell. -/
theorem ParamCells.overwrite (cells : ParamCells prog ps store rest) (grown : Overwrites rest store new) :
    ParamCells prog ps new rest := by
  refine ⟨cells.length, fun p b mem => ?_, cells.apart⟩
  obtain ⟨name, r, w, bound, part, whole, root⟩ := cells.cells p b mem
  rcases root with root | ⟨ty, s, fs, slot⟩
  · obtain ⟨i, path⟩ := r
    subst root
    rw [partAt_root] at part
    refine ⟨name, ⟨i, []⟩, ?_⟩
    generalize p.ty = t at bound whole ⊢
    rcases whole with whole | ⟨⟨u, rfl⟩, value⟩
    · cases whole with
      | scalar typed =>
        obtain ⟨w', slot, typed'⟩ := grown.scalar part typed
        exact ⟨w', bound, by rw [partAt_root]; exact slot, .inl (.scalar typed'), .inl rfl⟩
      | struct found fields =>
        have held := WholeValue.struct found fields
        exact ⟨_, bound, by rw [partAt_root]; exact grown.struct part held, .inl held, .inl rfl⟩
    · cases value with
      | scalar typed => cases typed
      | list elem typed =>
        exact ⟨_, bound, by rw [partAt_root]; exact grown.list part,
          .inr ⟨⟨_, rfl⟩, .list elem typed⟩, .inl rfl⟩
  · have kept := grown.keepsStruct (partAt_lt part) slot
    exact ⟨name, r, w, bound, by simpa only [partAt, kept] using part, whole,
      .inr ⟨ty, s, fs, kept.trans slot⟩⟩

/-- Installing the same receiver on both sides preserves the relation
between a store and its scalar overwrites. -/
theorem Overwrites.setReceiver (grown : Overwrites rest store new) (loc : Nat) (w : Value) :
    Overwrites rest (store.setIfInBounds loc w) (new.setIfInBounds loc w) := by
  refine ⟨by simpa using grown.size, fun i lt => ?_⟩
  simp only [Array.size_setIfInBounds] at lt
  by_cases same : loc = i
  · subst i
    exact .inl (by rw [Array.getElem?_setIfInBounds_self_of_lt (Nat.lt_of_lt_of_le lt grown.size),
      Array.getElem?_setIfInBounds_self_of_lt lt])
  · rw [Array.getElem?_setIfInBounds_ne same, Array.getElem?_setIfInBounds_ne same]
    exact grown.cells i lt

/-- An assignment to a mutable scalar parameter preserves the environment
and may overwrite only scalar cells of the ordinary parameters. -/
theorem writeInitializerParam {name : Name} {loc fuel : Nat} {m : Machine} {p : Param} {e : Expr}
    (cells : ParamCells prog ps m.store rest) (unique : ("self" :: ps.map Param.name).Nodup)
    (mem : p ∈ ps) (mutableParam : p.conv = .mutable) (sc : scalarParam p = true)
    (value : ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) m
      (fun w store => WholeValue prog p.ty w ∧ Overwrites rest m.store store)) (refs : Bool) :
    Executes (execStmt prog fuel refs (receiverEnv name loc rest) (.assign (.var p.name) e)) m
      (fun env store => env = receiverEnv name loc rest ∧ Overwrites rest m.store store) := by
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    obtain ⟨b, hb⟩ := exists_zip_of_mem_left cells.length.symm mem
    obtain ⟨named, ⟨i, path⟩, old, bound, part, whole, root⟩ := cells.cells _ _ hb
    have scalar := (scalarParam_parts sc).2
    have atRoot : path = [] := by
      rcases root with h | ⟨⟨s, ty⟩, _⟩
      · exact h
      · rcases scalar with h | h <;> rw [h] at ty <;> cases ty
    subst path
    rw [partAt_root] at part
    have member := (List.of_mem_zip hb).2
    have distinct : ((receiverEnv name loc rest).map Prod.fst).Nodup := by
      simpa [receiverEnv, cells.names] using unique
    have binding : (receiverEnv name loc rest).lookup p.name = some (varBinding i (paramState p)) := by
      have got := lookup_of_mem distinct (List.mem_cons_of_mem _ member)
      obtain ⟨_, ty, _, owns, _⟩ := paramState_scalar sc
      rw [named, bound, mutableParam] at got
      rw [varBinding, owns, mutableParam, ty]
      exact got
    have target : ∃ a ∈ rest, a.2.ref.loc = i := ⟨b, member, by rw [bound]⟩
    apply Executes.nested 1
    apply (assignVariable binding n (value n (Nat.lt_succ_self n))).bind
    rintro ⟨w, r⟩ s ⟨⟨typed, grown⟩, rfl⟩
    obtain ⟨prior, slot, held⟩ := grown.scalar part (whole.toScalar scalar)
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ state stored
    have written := grown.trans (Overwrites.setCell target slot held (typed.toScalar scalar).narrow)
    have full := (WholeValue.scalar (prog := prog) held).notEmpty
    simp only [full]
    apply (destroyScalar held prog n state).bindExec
    exact Executes.pure ⟨rfl, by rw [stored]; exact written⟩

end MojoGrimoire.Soundness
