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
    {es : Storage Value} {cap loc : Nat} (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩)
    (slot : m.store[loc]? = some (.list es cap)) (fuel : Nat)
    (index : ∀ n, n < fuel → Executes (evalExpr prog n env i) m
      (fun v store => ValueOf .int v ∧ Overwrites env m.store store)) :
    Executes (placeRef prog fuel env (.index (.var x) i)) m
      (fun r store => (∃ j, j < es.length ∧ r = ⟨loc, [.elem j]⟩) ∧ Overwrites env m.store store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    simp only [placeRef, placePart, bind_assoc]
    refine Executes.nested 1 ((variableResult lookup prog n m).bindExec ?_)
    refine (index n (Nat.lt_succ_self n)).bind ?_
    rintro v s ⟨int, grown⟩
    obtain ⟨k, asI⟩ := (int.scalar (.inl rfl)).asInt
    simp only [asI, pure_bind, root, indexedRef, Result.read, bind_assoc]
    refine (readListRoot (grown.list slot)).bindExec ?_
    simp only [bind_assoc, pure_bind, Result.location]
    refine (positionRuns es.length k s).bind ?_
    rintro j s' ⟨lt, same⟩
    exact Executes.pure ⟨⟨j, lt, rfl⟩, same ▸ grown⟩

/-- A list element assignment evaluates its index and makes the
initial bounds check before evaluating the right-hand expression. Then
it locates the fixed element again and stores the value there. The list is
unchanged until then, and so is every cell but the scalars that the two
expressions write. -/
theorem assignElemAt {prog : Program} {env : Env} {m : Machine} {x : Name} {v : VarState}
    {i e : Expr} {u : Ty} {es : Storage Value} {cap loc : Nat} {conv : Option Conv}
    {store : Value → Ref → EvalM Unit} {post : Unit → Array Value → Prop}
    (lookup : env.lookup x = some (varBinding loc v conv))
    (list : v.ty = .list u) (slot : m.store[loc]? = some (.list es cap)) (fuel : Nat)
    (index : Executes (evalExpr prog fuel env i) m
      (fun w store => ValueOf .int w ∧ Overwrites env m.store store))
    (plain : PlainValue e)
    (rhs : ∀ state : Machine, Overwrites env m.store state.store →
      Executes (evalExpr prog fuel env e true) state
        (fun w store => ValueOf u w ∧ Overwrites env state.store store))
    (next : ∀ w j (s : Machine), ValueOf u w → j < es.length → Overwrites env m.store s.store →
      Executes (store w ⟨loc, [.elem j]⟩) s post) :
    Executes (assignTo prog env (placeRef prog fuel env) (evalOperand prog fuel env)
      (loadOperand prog fuel env) (evalExpr prog fuel env) (evalExpr prog fuel env · true)
      (loadGetter prog fuel env) store (.index (.var x) i) e) m post := by
  have notScalar : Interp.intElem prog env (.index (.var x) i) = none := by
    simp [Interp.intElem, Interp.placeTy, lookup, varBinding, list, Ty.isNum]
  have keep : ∀ q, locatedDrops (.index (.var x) i) q e = e := by
    intro q
    cases e <;> first | rfl | exact absurd rfl (plain.kept _ _ _ _)
  have root : (varBinding loc v conv).ref = ⟨loc, []⟩ := rfl
  have literal (k : Int) (s : Machine) (ext : Overwrites env m.store s.store) :
      Executes (placeRef prog fuel env (.index (.var x) (.int k))) s
        (fun r store => (∃ j, j < es.length ∧ r = ⟨loc, [.elem j]⟩) ∧ Overwrites env s.store store) := by
    apply elemRefAt lookup root (ext.list slot) fuel
    intro n _
    exact Gives.exec ⟨_, (ScalarValue.intLit k).valueOf, fun _ _ => readInt ..⟩
  simp only [assignTo, splitPlace, lookup, varBinding, Option.any_some, Bool.false_eq_true, ite_false, pure_bind,
    notScalar, fixIndices, bind_assoc, keep]
  refine index.bind fun w s ⟨isInt, first⟩ => ?_
  obtain ⟨k, asI⟩ := (isInt.scalar (.inl rfl)).asInt
  simp only [asI, pure_bind]
  refine (literal k s first).bind fun _ s1 ⟨_, located⟩ => ?_
  have first := first.trans located
  refine (rhs s1 first).bind fun w s2 ⟨ty, evaluated⟩ => ?_
  have all := first.trans evaluated
  refine (literal k s2 all).bind fun r s3 ⟨⟨j, inside, eq⟩, relocated⟩ => ?_
  exact eq ▸ next w j s3 ty inside (all.trans relocated)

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
    | @list _ es cap _ counted typed =>
      obtain ⟨_, lookup⟩ := lookup
      have nameLookup : env.lookup x = some (varBinding loc v _) := name ▸ lookup
      have safe := calls.mono (Nat.le_succ n)
      have value : ValueTy u := by rcases elem with h | h <;> simp [ValueTy, h]
      have other : assignsSelf (.index (.var x) i) e = false := by
        cases itself : assignsSelf (.index (.var x) i) e with
        | false => rfl
        | true => exact absurd (rhs.plain.1.self itself).2 (by simp [splitPlace.indexed])
      obtain ⟨k, run⟩ := execStmt_assign (n := n) (refs := false) (env := env) rhs.plain.1 frame.structs other
      rw [run]
      apply Executes.nested 1
      refine Executes.bind (q := fun _ store => ScalarFrame prog store vars env ∧ Confined env env m.store store)
        (assignElemAt nameLookup list slot n (frame.eval safe index (.inl rfl)).value rhs.plain.1
          (fun s grown => by
            rw [rhs.plain.1.standing rhs.plain.2]
            exact (ScalarFrame.eval (frame.overwrite grown) safe rhs value).value) ?_)
        fun _ _ ⟨after, confined⟩ => Executes.pure (ScopePost.same after rfl confined)
      intro w j s hw inBounds grown
      have at_ : es[j]? = some (es.elem j) := by rw [getElem?_pos es j inBounds]; rfl
      have old := typed _ (mem_of_getElem? at_)
      have present : (Value.list es cap).part [.elem j] = some (es.elem j) := by simp [Value.part, at_]
      have now := grown.list slot
      unfold storeInto
      refine (inspectPart now present).bindExec ?_
      refine (writeListElem now inBounds w.narrow).bind fun _ s1 written => ?_
      have nonempty : (es.elem j).empty = false := by
        have scalarEmpty {t w} (hw : ScalarValue t w) : w.empty = false := by cases hw <;> rfl
        exact scalarEmpty old
      have newList : ∀ a ∈ (es.set j w.narrow).toList, ScalarValue u a := by
        intro a mem
        rw [Storage.toList_set] at mem
        rcases List.mem_or_eq_of_mem_set mem with before | rfl
        · exact typed a before
        · exact (hw.scalar elem).narrow.narrow
      have named : ∃ b ∈ named env, b.2.ref.loc = loc := ⟨_, frame.bound (List.mem_of_find?_eq_some found) lookup, rfl⟩
      have updated := ScalarFrame.writeSame (frame.overwrite grown) (name.symm ▸ found) lookup writable
        (cell.replaceList (cap' := cap) list elem (counted.set j w.narrow) newList)
      have done : ScalarFrame prog s1.store vars env ∧ Confined env env m.store s1.store := ⟨written.symm ▸ updated,
        (Confined.ofOverwrites grown).trans (written.symm ▸ Confined.set _ named fun _ _ eq => by rw [now] at eq; cases eq)⟩
      refine Executes.unlessKeptOver (fun _ => done) ?_
      simp only [nonempty, Bool.false_eq_true, ite_false]
      exact (destroyScalar old prog k s1).executes.weaken fun _ _ ⟨_, same⟩ => same ▸ done

end MojoGrimoire.Soundness
