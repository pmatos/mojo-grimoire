import MojoGrimoire.Check.ElaborationCallState
import MojoGrimoire.Check.ElaborationReceiverAccepted
import MojoGrimoire.Check.ElaborationReceiverBodies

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
    (found : findStruct prog name = some sd) (init : sd.init = some fd)
    (signature : fd.params = ⟨.out, "self", .struct name⟩ :: ps) :
    callSig prog name = .ok ⟨none, ps, .struct name, none, false⟩ := by
  simp only [callSig, found, init, signature]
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

/-- A successful flow pass of an initializer includes its signature,
the block from its parameter state and, on ordinary fallthrough, the
exit tests. -/
theorem checkInit_block {prog : Program} {s : Name} {fd : FunDecl} {r : BodyResult}
    (ok : checkInit prog false .flow .ends s fd = .ok r) :
    checkSignature prog fd = .ok () ∧
    fd.result = .noneType ∧ fd.origin = none ∧
    ∃ st, (checkBlock prog fd fd.body).run
        (PassBodyPreservation.initial prog fd false .flow .ends false (resolvedInOrder prog)) = .ok ((), st) ∧
      (st.live = true → exitOutside fd.body = none →
        ∃ last, (checkExit prog).run st = .ok ((), last)) := by
  unfold checkInit at ok
  obtain ⟨u, shape, body⟩ := bind_ok _ _ ok
  obtain ⟨result, origin⟩ := init_shape_result s fd u shape
  rw [checkBody_run] at body
  obtain ⟨_, signature, body⟩ := bind_ok _ _ body
  obtain ⟨_, _, body⟩ := bind_ok _ _ body
  obtain ⟨_, run, _⟩ := bind_ok _ _ body
  simp only [bodyRun, StateT.run_bind] at run
  obtain ⟨⟨_, st⟩, block, run⟩ := bind_ok _ _ run
  refine ⟨signature, result, origin, st, block, ?_⟩
  intro live quiet
  have noResult : (fd.result != Ty.noneType || fd.origin.isSome) = false := by simp [result, origin]
  simp only [quiet, StateT.run_get, pure_bind, live, Bool.not_true, noResult, Bool.false_eq_true,
    ite_false, StateT.run_bind] at run
  obtain ⟨⟨_, last⟩, exit, _⟩ := bind_ok _ _ run
  exact ⟨last, exit⟩

/-- The receiver comes last in the entry records. The remaining
parameters are ordinary when none shares the receiver's name. -/
theorem bodyStates_initializer {prog : Program} {fd : FunDecl} {sd : StructDecl} {ps : List Param}
    (found : findStruct prog sd.name = some sd) (named : fd.name = "__init__")
    (signature : fd.params = ⟨.out, "self", .struct sd.name⟩ :: ps)
    (distinct : "self" ∉ ps.map Param.name) :
    bodyStates prog fd = ps.reverse.map paramState ++
      [initSelfState ⟨.out, "self", .struct sd.name⟩ sd.fields.isEmpty] := by
  simp only [bodyStates, signature, named, List.reverse_cons, List.map_append,
    List.map_cons, List.map_nil, fieldless, found, Option.any_some, beq_self_eq_true, Bool.and_self, ite_true]
  congr 1
  apply List.map_congr_left
  intro prm mem
  have ne : prm.name ≠ "self" := fun eq => distinct (List.mem_map.mpr ⟨prm, List.mem_reverse.mp mem, eq⟩)
  simp [ne]

/-- The state after the first statement is the entry to the remaining block. -/
theorem checkBlock_step {prog : Program} {fd : FunDecl} {stmt : Stmt}
    {body : List Stmt} {s last : State}
    (ok : (checkBlock prog fd (stmt :: body)).run s = .ok ((), last)) :
    ∃ mid, (checkStmt prog fd stmt).run {s with changes := []} = .ok ((), mid) ∧
      (checkBlock prog fd body).run mid = .ok ((), last) := by
  rw [checkBlock_cons, StateT.run_bind, StateT.run_modify, pure_bind] at ok
  obtain ⟨⟨⟩, mid, step, rest⟩ := CallInput.bind_success ok
  exact ⟨mid, step, rest⟩

/-- At the head of a block a field assignment starts with an empty
change history, then passes its final state to the rest of the block. -/
theorem checkBlock_assignment {prog : Program} {fd : FunDecl} {p : Place} {e : Expr}
    {body : List Stmt} {s last : State}
    (ok : (checkBlock prog fd (.assign p e :: body)).run s = .ok ((), last)) :
    ∃ mid, (checkSimple prog fd (.assign p e)).run {s with changes := []} = .ok ((), mid) ∧
      (checkBlock prog fd body).run mid = .ok ((), last) := by
  obtain ⟨mid, step, rest⟩ := checkBlock_step ok
  simp only [checkStmt] at step
  exact ⟨mid, step, rest⟩

/-- Assignments introduce no loop exits. -/
theorem exitOutside_assignment (p : Place) (e : Expr) (body : List Stmt) :
    exitOutside (.assign p e :: body) = exitOutside body := by
  simp [exitOutside, blockExitOutside, stmtExitOutside]

/-- A reachable initializer exit in the flow phase checks its bindings. -/
theorem initializerExitActive {s : State} (live : s.live = true) (flow : s.phase = .flow) :
    ReceiverPreservation.ExitActive s = true := by
  rw [ReceiverPreservation.ExitActive, live, flow]
  rfl

/-- No parameter is a local reference binding, whatever its convention. -/
theorem paramState_notAlias (p : Param) (os : List Place) (mu sub temp : Bool) :
    (paramState p).access ≠ .alias os mu sub temp := by
  cases conv : p.conv <;> simp [paramState, conv]

end MojoGrimoire.Check
