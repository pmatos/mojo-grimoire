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

/-- An assignment to a mutable scalar parameter preserves the environment
and may overwrite only scalar cells of the ordinary parameters. -/
theorem writeInitializerParam {name : Name} {loc fuel : Nat} {m : Machine} {p : Param} {e : Expr}
    (cells : ParamCells prog ps m.store rest) (unique : ("self" :: ps.map Param.name).Nodup)
    (mem : p ∈ ps) (mutableParam : p.conv = .mutable) (sc : scalarParam p = true) (plain : PlainValue e)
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
    have binding : (receiverEnv name loc rest).lookup p.name = some (varBinding i (paramState p)) := by
      have got := lookup_of_mem distinct (List.mem_cons_of_mem _ member)
      obtain ⟨_, ty, _, owns, _⟩ := paramState_scalar sc
      rw [named, bound, mutableParam] at got
      rw [varBinding, owns, mutableParam, ty]
      exact got
    have target : ∃ a ∈ rest, a.2.ref.loc = i := ⟨b, member, by rw [bound]⟩
    rw [execStmt_assign plain]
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
    simp only [full]
    exact (destroyScalar held prog n state).executes.weaken fun _ _ ⟨_, same⟩ => by rw [same, stored]; exact written

end MojoGrimoire.Soundness
