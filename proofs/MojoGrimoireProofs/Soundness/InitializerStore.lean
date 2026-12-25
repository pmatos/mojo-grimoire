import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.RefWrite
import MojoGrimoireProofs.Soundness.ScalarLocals

/-!
Scalar assignments during construction. The store can grow while the
assigned expression runs, and its effects may include an earlier write
to the same parameter. The old value to destroy is the one present
after evaluating the expression.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {ps : List Param} {rest : Env} {store new : Array Value}

/-- Overwrites keep every parameter whole at its type, including
a borrowed field whose containing cell changes. -/
theorem ParamCellsAt.overwrite {fields parts} (cells : ParamCellsAt parts prog ps store rest)
    (grown : OverwritesAt fields rest store new)
    (valid : fields = [] ∨ checkProgram prog = .ok () := by left; rfl) :
    ParamCellsAt parts prog ps new rest := by
  refine ⟨cells.length, fun p b mem => ?_, cells.apart⟩
  obtain ⟨name, r, w, bound, part, whole, root⟩ := cells.cells p b mem
  refine ⟨name, r, ?_⟩
  rcases whole with whole | ⟨⟨u, ty⟩, value⟩
  · obtain ⟨next, now, typed⟩ := grown.whole part whole (fun _ _ => valid)
    exact ⟨next, bound, now, .inl typed, root.imp_right fun h => ⟨h.1, h.2.1, grown.root h.2.2⟩⟩
  · have atRoot := root.resolve_right fun h => h.2.1 u ty
    obtain ⟨i, path⟩ := r
    subst atRoot
    rw [partAt_root] at part
    rw [ty] at value
    cases value with
    | scalar typed => cases typed
    | list elem counted typed =>
      exact ⟨_, bound, by rw [partAt_root]; exact grown.list part,
        .inr ⟨⟨_, ty⟩, ty.symm ▸ LocalValue.list elem counted typed⟩, .inl rfl⟩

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
    exact grown.changes i lt

/-- An assignment to a mutable scalar parameter preserves the environment
and may overwrite only scalar cells of the ordinary parameters. -/
theorem writeInitializerParam {name : Name} {loc fuel : Nat} {m : Machine} {p : Param} {e : Expr}
    (cells : ParamCells prog ps m.store rest) (unique : (frameMark.1 :: "self" :: ps.map Param.name).Nodup)
    (mem : p ∈ ps) (mutableParam : p.conv = .mutable) (sc : scalarParam p = true) (plain : PlainValue e)
    (structs : PlainStructs prog)
    (value : ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e true) m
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
      rcases root with h | ⟨⟨read, _⟩ | ⟨bad, _⟩, _⟩
      · exact h
      · rw [mutableParam] at read; cases read
      · cases bad
    subst path
    rw [partAt_root] at part
    have member := (List.of_mem_zip hb).2
    have distinct : ((receiverEnv name loc rest).map Prod.fst).Nodup := by
      simpa [receiverEnv, cells.names] using unique
    have binding : (receiverEnv name loc rest).lookup p.name = some (varBinding i (paramState p) (some p.conv)) := by
      have got := lookup_of_mem distinct (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
      obtain ⟨_, ty, _, owns, _⟩ := paramState_scalar sc
      rw [named, bound, mutableParam] at got
      rw [varBinding, owns, mutableParam, ty]
      exact got
    have target : ∃ a ∈ Soundness.named rest, a.2.ref.loc = i :=
      ⟨b, by rwa [cells.named], by rw [bound]⟩
    cases itself : assignsSelf (.var p.name) e with
    | true =>
      obtain ⟨k, run⟩ := execStmt_self (n := n) (refs := refs) (env := receiverEnv name loc rest) plain structs itself
      rw [run]
      apply Executes.nested 1
      apply (readVariableRef binding prog k m).bindExec
      apply (putBackRoot part (whole.toScalar scalar)).bind
      intro _ state stored
      exact Executes.pure ⟨rfl, by rw [stored]; exact Overwrites.refl rest _⟩
    | false =>
    obtain ⟨k, run⟩ := execStmt_assign (n := n) (refs := refs) (env := receiverEnv name loc rest) plain structs itself
    rw [run]
    apply Executes.nested 1
    refine Executes.bind (q := fun _ store => Overwrites rest m.store store)
      (assignVariable binding n (value n (Nat.lt_succ_self n)) ?_) fun _ _ held => Executes.pure ⟨rfl, held⟩
    rintro w s ⟨typed, grown⟩
    unfold storeInto
    obtain ⟨prior, slot, held⟩ := grown.scalar part (whole.toScalar scalar)
    apply (inspectRoot slot).bindExec
    apply (writeRoot slot w.narrow).bind
    intro _ state stored
    have written := grown.trans (Overwrites.setCell target slot held (typed.toScalar scalar).narrow)
    have full := (WholeValue.scalar (prog := prog) held).notEmpty
    refine Executes.unlessKeptOver (fun _ => stored ▸ written) ?_
    simp only [full]
    exact (destroyScalar held prog k state).executes.weaken fun _ _ ⟨_, same⟩ => by rw [same, stored]; exact written

end MojoGrimoire.Soundness
