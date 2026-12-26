import MojoGrimoireProofs.Check.ElaborationCallState
import MojoGrimoireProofs.Check.ElaborationReceiverAccepted

/-!
The initializer selected for a struct occurs in the flow phase, including
when the recorded declaration order is incomplete. Its shape rules out
a missing result, so a reachable end with no loop exit outside a loop
must have passed the exit tests.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core ReceiverPreservation

/-- At a construction the caller supplies the parameters after `out self`
and receives a value of the struct type. -/
theorem callSig_initializer {prog : Program} {name : Name} {sd : StructDecl} {fd : FunDecl} {ps : List Param}
    (ordinary : OrdinaryCallee name)
    (found : Check.Declares prog name sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps) :
    callSig prog name = .ok ⟨none, ps, .struct name, none, false⟩ := by
  rw [callSig_declaredInit ordinary found.found init (by rw [signature, found.name]; rfl), signature, found.name]
  rfl

/-- A struct with an explicit initializer has a visit to that initializer
in its scheduled members. The complete order counts it once and the
default order places it after the fields. -/
theorem schedule_initializer {prog : Program} {i : Nat} {sd : StructDecl} {fd : FunDecl}
    (atIndex : prog.structs[i]? = some sd) (init : sd.init = some fd) :
    ∃ ms, Decl.struct i ms ∈ prog.declOrder ∧ Member.init ∈ ms := by
  obtain ⟨ms, visit⟩ := schedule_struct prog i sd atIndex
  unfold Program.declOrder at visit ⊢
  split
  · rename_i complete
    rw [ite_eq_left complete] at visit
    have order := (Bool.and_eq_true_iff.mp complete).2
    simp only [Program.completeOrder, Bool.and_eq_true] at order
    have members := List.all_eq_true.mp order.2 _ visit
    simp only [List.getElem?_toArray, atIndex, Option.any_some, StructDecl.completeMembers,
      Bool.and_eq_true, beq_iff_eq] at members
    have count : 0 < ms.count .init := by simp [members.1.2, init]
    rw [List.count_eq_countP] at count
    obtain ⟨m, mem, isInit⟩ := List.countP_pos_iff.mp count
    refine ⟨ms, visit, ?_⟩
    cases m <;> first | exact mem | cases isInit
  · refine ⟨sd.defaultMembers, ?_, by simp [StructDecl.defaultMembers, init]⟩
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨(i, sd), ?_, rfl⟩
    exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_range (List.getElem?_eq_some_iff.mp atIndex).choose, atIndex⟩)

/-- The selected initializer contributes its own flow action to the
program's sequence of bodies. -/
theorem initializer_action {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (member : sd ∈ prog.structs) (init : sd.init = some fd) :
    (sd.name ++ ".__init__", fun st => checkInit prog false .flow st sd.name fd) ∈
      declBodies prog false .flow := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨ms, visit, scheduled⟩ := schedule_initializer atIndex init
  apply List.mem_flatMap.mpr
  refine ⟨.struct i ms, visit, ?_⟩
  simp only [atIndex, List.mem_filterMap]
  exact ⟨.init, scheduled, by simp [memberCheck, init]⟩

/-- An initializer retains the declared type of its `out self`, which starts
whole when it has no fields. -/
theorem bodyStates_initializer {prog : Program} {fd : FunDecl} {t : Ty} {ps : List Param}
    (named : fd.name = "__init__") (signature : fd.params = ⟨.out, "self", t⟩ :: ps)
    (other : ∀ p ∈ ps, p.name ≠ "self") :
    bodyStates prog fd = ps.reverse.map paramState ++ [initSelfState ⟨.out, "self", t⟩ (fieldless prog t)] := by
  simp only [bodyStates, signature, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro p mem
    simp [other p (List.mem_reverse.mp mem)]
  · rw [named, show initName "__init__" = true from by decide +kernel]
    rfl

/-- A statement that calls for no reference starts with an empty change
history, where no error could have left the statement before and an error can
reach the handler around it. -/
theorem prepareRefs_quiet (prog : Program) {stmt : Stmt} {s : State} (quiet : s.raising = false)
    (reached : s.phantom = false)     (calls : stmt.refCalls = []) :
    (prepareRefs prog stmt).run s = .ok ((), {s with changes := .empty}) := by
  have edge : leaveEdge.run s = .ok ((), s) := by
    rw [leaveEdge, StateT.run_bind]
    show (if s.raising = true then _ else pure () : CheckM Unit).run s = _
    rw [quiet]
    rfl
  unfold prepareRefs
  rw [StateT.run_bind, edge]
  simp only [calls]
  cases stmt <;>
    first
      | rfl
      | (show (if s.phantom = true then _ else _ : CheckM Unit).run s = _
         rw [ite_eq_right_of_eq_false _ _ (show (s.phantom = true) = False by simp [reached])]
         rfl)

/-- The state after the first statement is the entry to the remaining block. -/
theorem checkBlock_step {prog : Program} {fd : FunDecl} {stmt : Stmt}
    {body : List Stmt} {s last : State} (quiet : s.raising = false) (reached : s.phantom = false) (calls : stmt.refCalls = [])
    (ok : (checkBlock prog fd (stmt :: body)).run s = .ok ((), last)) :
    ∃ mid, (checkStmt prog fd stmt).run {s with changes := .empty} = .ok ((), mid) ∧
      (checkBlock prog fd body).run mid = .ok ((), last) := by
  rw [checkBlock_cons] at ok
  obtain ⟨⟨⟩, _, start, ok⟩ := CallInput.bind_success ok
  rw [prepareRefs_quiet prog quiet reached calls] at start
  cases start
  obtain ⟨⟨⟩, mid, step, rest⟩ := CallInput.bind_success ok
  exact ⟨mid, step, rest⟩

/-- At the head of a block a field assignment starts with an empty
change history, then passes its final state to the rest of the block. -/
theorem checkBlock_assignment {prog : Program} {fd : FunDecl} {p : Place} {e : Expr}
    {body : List Stmt} {s last : State} (quiet : s.raising = false) (reached : s.phantom = false) (calls : (Stmt.assign p e).refCalls = [])
    (ok : (checkBlock prog fd (.assign p e :: body)).run s = .ok ((), last)) :
    ∃ mid, (checkSimple prog fd (.assign p e)).run {s with changes := .empty} = .ok ((), mid) ∧
      (checkBlock prog fd body).run mid = .ok ((), last) := by
  obtain ⟨mid, step, rest⟩ := checkBlock_step quiet reached calls ok
  simp only [checkStmt] at step
  exact ⟨mid, step, rest⟩

/-- Assignments introduce no loop exits. -/
theorem exitOutside_assignment (p : Place) (e : Expr) (body : List Stmt) :
    exitOutside (.assign p e :: body) = exitOutside body := by
  simp [exitOutside, blockExitOutside, blockExitFrom, stmtExitFrom]

/-- No parameter whose type is no view is a local reference binding, whatever
its convention. -/
theorem paramState_notAlias (p : Param) (plain : ∀ u k, p.ty ≠ .listIter u (.view k)) (os : List Place) (ss : List Shape) (mu : Bool) (temp : Bool) :
    (paramState p).access ≠ .alias os ss mu temp := by
  have held (a : Access) (notAlias : a ≠ .alias os ss mu temp) : paramState.held p a ≠ .alias os ss mu temp := by
    unfold paramState.held
    split
    · next u k eq => exact absurd eq (plain u k)
    · exact notAlias
  have fixed (a : Access) (s : List ShapeStep) (notAlias : a ≠ .alias os ss mu temp) :
      paramState.fixed p a s ≠ .alias os ss mu temp := by
    unfold paramState.fixed
    split
    · next eq => exact absurd eq (plain _ _)
    · exact notAlias
  cases conv : p.conv <;> simp only [paramState, conv]
  all_goals first | exact held _ nofun | exact fixed _ _ nofun | exact nofun

end MojoGrimoire.Check
