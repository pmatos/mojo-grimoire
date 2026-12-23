import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.ScalarRead
import MojoGrimoireProofs.Soundness.ScalarScope

/-! An element assignment checks and fixes its numeric index
before evaluating its value. It writes one element of the same list, of a
variable that is no reference. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Location of a list element exposes its exact root cell and index. -/
theorem elemRefAt {prog : Program} {env : Env} {m : Machine} {x : Name} {b : Binding} {i : Expr}
    {es : List Value} {loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es)) (fuel : Nat)
    (index : ∀ n, n < fuel → Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ Overwrites env m.store store)) :
    Executes (placeRef prog fuel env (.index (.var x) i)) m
      (fun r store => (∃ j, j < es.length ∧ r = ⟨loc, [.elem j]⟩) ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [placeRef]
    refine Executes.nested 1 ((readVariableRef lookup prog n m).bindExec ?_)
    refine (index n (Nat.lt_succ_self n)).bind ?_
    rintro v s ⟨int, grown⟩
    obtain ⟨k, asI⟩ := (int.scalar (.inl rfl)).asInt
    simp only [asI, pure_bind, root]
    refine (readListRoot (grown.list slot)).bindExec ?_
    refine (positionRuns es.length k s).bind ?_
    rintro j s' ⟨lt, same⟩
    exact Executes.pure ⟨⟨j, lt, rfl⟩, same ▸ grown⟩

/-- Preparing a list element assignment evaluates its index and makes the
initial bounds check before evaluating the right-hand expression. Then
it locates the fixed element again. A successful preparation retains the
unchanged list as well as the scalar writes made by the two expressions. -/
theorem assignElemAt {prog : Program} {env : Env} {m : Machine} {x : Name} {v : VarState}
    {i e : Expr} {u : Ty} {es : List Value} {loc : Nat} (lookup : env.lookup x = some (varBinding loc v))
    (list : v.ty = .list u) (slot : m.store[loc]? = some (.list es)) (fuel : Nat)
    (index : Executes (evalExpr prog fuel env i) m
      (fun w store => ValueOf .int w ∧ Overwrites env m.store store))
    (plain : ∀ inner pre early post, e ≠ .withDrops inner pre early post)
    (rhs : ∀ state : Machine, Overwrites env m.store state.store →
      Executes (evalExpr prog fuel env e) state
        (fun w store => ValueOf u w ∧ Overwrites env state.store store)) :
    Executes (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (.index (.var x) i) e) m
      (fun p store => ValueOf u p.1 ∧ (∃ j, j < es.length ∧ p.2 = ⟨loc, [.elem j]⟩) ∧
        Overwrites env m.store store) := by
  have notScalar : Interp.intElem prog env (.index (.var x) i) = none := by
    simp [Interp.intElem, Interp.placeTy, lookup, varBinding, list]
  have keep : ∀ q, locatedDrops (.index (.var x) i) q e = e := by
    intro q
    cases e <;> first | rfl | exact absurd rfl (plain _ _ _ _)
  have root : (varBinding loc v).ref = ⟨loc, []⟩ := rfl
  have literal (k : Int) (s : Machine) (ext : Overwrites env m.store s.store) :
      Executes (placeRef prog fuel env (.index (.var x) (.int k))) s
        (fun r store => (∃ j, j < es.length ∧ r = ⟨loc, [.elem j]⟩) ∧ Overwrites env s.store store) := by
    apply elemRefAt lookup root (ext.list slot) fuel
    intro n _
    exact Gives.exec ⟨_, (ScalarValue.intLit k).valueOf, fun _ => readInt ..⟩
  simp only [assignTo, splitPlace, lookup, varBinding, Bool.false_eq_true, ite_false, pure_bind,
    notScalar, fixIndices, bind_assoc, keep]
  refine index.bind fun w s ⟨isInt, first⟩ => ?_
  obtain ⟨k, asI⟩ := (isInt.scalar (.inl rfl)).asInt
  simp only [asI, pure_bind]
  refine (literal k s first).bind fun _ s1 ⟨_, located⟩ => ?_
  have first := first.trans located
  refine (rhs s1 first).bind fun w s2 ⟨ty, evaluated⟩ => ?_
  have all := first.trans evaluated
  refine (literal k s2 all).bind fun r _ ⟨selected, relocated⟩ => ?_
  exact Executes.pure ⟨ty, selected, all.trans relocated⟩

/-- A list element assignment, with a checked scalar index and value,
runs in the frame it started from. Only the assigned list and the scalar
cells its expressions overwrite can change. -/
theorem RunsStmt.assignElem {prog : Program} {res : Ty} {vars : List VarState} {x : Name} {v : VarState}
    {i e : Expr} {u : Ty} (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
    (writable : v.access ≠ .readOnly) (list : v.ty = .list u)
    (elem : u = .int ∨ u = .bool) (init : initialized v.uninit [] = true)
    (index : ScalarTyped prog vars i .int) (rhs : ScalarTyped prog vars e u) :
    RunsStmt prog res vars vars true (.assign (.index (.var x) i) e) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨loc, w, lookup, slot, cell⟩ :=
      frame.lookupLocal (List.mem_of_find?_eq_some found) access (fun S eq => by rw [list] at eq; cases eq)
    have complete := cell.full init
    rw [list] at complete
    cases complete with
    | scalar typed => cases typed
    | @list _ es _ typed =>
      have nameLookup : env.lookup x = some (varBinding loc v) := name ▸ lookup
      have safe := calls.mono (Nat.le_succ n)
      have value : ValueTy u := by rcases elem with h | h <;> simp [ValueTy, h]
      have plain : ∀ inner pre early post, e ≠ .withDrops inner pre early post := by
        intro inner pre early post eq
        subst eq
        cases rhs
      have prepare := assignElemAt nameLookup list slot n (frame.eval safe index (.inl rfl)).value plain
        (fun s grown => (ScalarFrame.eval (frame.overwrite grown) safe rhs value).value)
      simp only [execStmt]
      apply Executes.nested 1
      apply prepare.bind
      rintro ⟨w, r⟩ s ⟨hw, ⟨j, inBounds, exactRef⟩, grown⟩
      change r = ⟨loc, [.elem j]⟩ at exactRef
      subst r
      have old := typed es[j] (List.getElem_mem inBounds)
      have present : (Value.list es).get [.elem j] = some es[j] := by simp [Value.get, inBounds]
      have now := grown.list slot
      refine (inspectPart now present).bindExec ?_
      refine (writeListElem now inBounds w.narrow).bind fun _ s1 written => ?_
      have nonempty : es[j].empty = false := by
        have scalarEmpty {t w} (hw : ScalarValue t w) : w.empty = false := by cases hw <;> rfl
        exact scalarEmpty old
      simp only [nonempty, Bool.false_eq_true, ite_false]
      apply (destroyScalar old prog n s1).bindExec
      have newList : ∀ a ∈ es.set j w.narrow, ScalarValue u a := by
        intro a mem
        rcases List.mem_or_eq_of_mem_set mem with before | rfl
        · exact typed a before
        · exact (hw.scalar elem).narrow
      have named : ∃ b ∈ env, b.2.ref.loc = loc := ⟨(v.name, varBinding loc v), lookup_mem lookup, rfl⟩
      have updated := ScalarFrame.writeSame (frame.overwrite grown) (name.symm ▸ found) lookup writable
        (cell.replaceList list elem newList)
      exact Executes.pure (ScopePost.same (written.symm ▸ updated) rfl
        ((Confined.ofOverwrites grown).trans (written.symm ▸ Confined.set _ named fun _ _ eq => by rw [now] at eq; cases eq)))

end MojoGrimoire.Soundness
