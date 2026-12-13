import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Soundness.FieldBody

/-! A function may pass on the parts that its caller allowed it to write. -/
namespace MojoGrimoireTest.Soundness.FieldBody
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def a : Param := ⟨.mutable, "a", .int⟩
private def b : Param := ⟨.mutable, "b", .int⟩
private def p : Param := ⟨.mutable, "p", .struct "Outer"⟩
private def bump : FunDecl :=
  {name := "bump", params := [a, b], result := .noneType, body :=
    [.assign (.var "a") (.int 7), .assign (.var "b") (.place (.var "a"))]}

private def field (side name : Name) : Place := .field (.field (.var "p") side) name
private def leftA := field "left" "a"
private def leftB := field "left" "b"
private def rightB := field "right" "b"
private def args : List Expr := [.place leftA, .place leftB]
private def relay : FunDecl :=
  {name := "relay", params := [p], result := .noneType, body :=
    [.assign leftA (.place rightB), .expr (.call "bump" args)]}

private def innerType : StructDecl :=
  ⟨"Pair", [("a", .int), ("b", .int)], .none, true, none, none, [], [], false, []⟩
private def outerType : StructDecl :=
  ⟨"Outer", [("left", .struct "Pair"), ("right", .struct "Pair")], .none, true, none, none, [], [], false, []⟩
private def program (caller : FunDecl) : Program :=
  ⟨[innerType, outerType],
    [bump, caller, {name := "main", params := [], result := .noneType, body := []}], []⟩
private def pairs := program relay

#guard checkProgram pairs matches .ok ()
#guard structFree pairs "bump"
private def readOnlyRelay := {relay with params := [{p with conv := .read}]}
#guard checkProgram (program {readOnlyRelay with body := [.assign leftA (.place rightB)]}) matches
  .error ⟨_, .immutablePlace _⟩
#guard checkProgram (program {readOnlyRelay with body := [.expr (.call "bump" args)]}) matches
  .error ⟨_, .immutablePlace _⟩
#guard checkProgram (program {relay with body := [.assign leftA (.bool true)]}) matches
  .error ⟨_, .typeMismatch .int .bool⟩
#guard checkProgram (program {relay with body := [.expr (.call "bump" [.place leftA, .place leftA])]}) matches
  .error ⟨_, .argumentExclusivity _⟩

private theorem bumpParams : ∀ q ∈ bump.params, FieldParam pairs q := by
  intro q mem
  simp [bump] at mem
  rcases mem with rfl | rfl <;> exact .inl ⟨.inr ⟨rfl, rfl⟩, passedByValue_mutable _ rfl⟩

/-- Neither parameter is assumed to name a root. Both assignments
run in the checked frame obtained when entering the function. -/
private theorem bumpBlock (ok : checkProgram pairs = .ok ()) (fuel : Nat) :
    FieldBlock pairs bump fuel := by
  obtain ⟨_, checked⟩ := accepted_fun_block (fd := bump) ok (.head _)
  obtain ⟨mid, step, rest⟩ := checkBlock_assignment (p := .var "a") (e := .int 7)
    (body := [.assign (.var "b") (.place (.var "a"))]) checked
  obtain ⟨last, next, _⟩ := checkBlock_assignment rest
  let s := funStart pairs bump .flow
  have entry : s.vars = [paramState b, paramState a] := by
    change bodyStates bump = _
    rw [bodyStates_of_no_out bump (fun q mem => (bumpParams q mem).noOut)]
    rfl
  have foundA : s.vars.find? (·.name == a.name) = some (paramState a) := by
    rw [entry]
    simp only [List.find?, paramState_name]
    rfl
  have foundB : s.vars.find? (·.name == b.name) = some (paramState b) := by
    rw [entry]
    simp only [List.find?, paramState_name]
    rfl
  have origins : RefFacts.VarOrigins s.vars := by
    intro v mem
    rw [entry] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact fun os m sub tmp h => (paramState_notAlias _ os m sub tmp h).elim
  intro n _ m env cells frame
  have permit := cells.permissions (fd := bump) frame bumpParams
  refine ⟨true, s.vars, fun _ => rfl, ?_⟩
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    have reads : CheckReads (checkExpr pairs (.int 7)) s (· = .int) := by
      rw [checkExpr_asValue, checkExprAs_int]
      exact CheckReads.pure _ rfl
    have plain := Untouched.scalarExpr_plain (.int 7) rfl
    obtain ⟨same, _, first⟩ := checkedScalarParam (prm := a) (fuel := n) ok foundA rfl (.inl rfl)
      origins (by rw [checkExpr_asValue, checkExprAs_int, checkExprAs_int])
      (Untouched.plainExpr_listUnknown plain) (Untouched.plainExpr_wrongIntLiteral plain)
      reads step frame permit
      (fun _ k _ => by
        have read : ReadOnly (evalExpr pairs k env (.int 7)) m (.intLit 7) := fun _ => readInt ..
        exact read.executes.weaken (by
          rintro _ _ ⟨rfl, rfl⟩
          exact ⟨.scalar (.intLit _), OverwritesAt.refl _ _⟩))
    rw [same] at first
    refine execFieldStep permit (.refl _) first ?_
    intro state frame permit
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      let s' := {mid with changes := []}
      have vars : s'.vars = s.vars := same
      have source : FieldSource pairs s'.vars (.place (.var "a")) (paramState a) .int := by
        rw [vars]
        have access := paramState_mutable (p := a) rfl
        exact .place (steps := []) (by rw [paramState_name]; rfl)
          (by rw [paramState_name]; exact foundA) (.inr (.inr access))
          (.inr ⟨by simp [access], .inl (paramState_ty a)⟩) (by rw [paramState_ty]; rfl)
      have frame' : ScalarFrameAt true pairs state.store s'.vars env := vars ▸ frame
      have permit' : FieldPermissions s'.vars env _ := vars ▸ permit
      obtain ⟨read, eval⟩ := source.scalarRead (s := s') (m := state) (.inl rfl) frame'
      obtain ⟨same', _, second⟩ := checkedScalarParam (prm := b) (fuel := k) ok (by rw [vars]; exact foundB)
        rfl (.inl rfl) (vars ▸ origins) (by rw [checkExpr_asValue, checkExprAs_place, checkExprAs_place])
        (Untouched.plainExpr_listUnknown source.plain) (Untouched.plainExpr_wrongIntLiteral source.plain)
        read next frame' permit' (fun _ j _ => (eval j).weaken (by
          rintro _ _ ⟨val, rfl⟩
          exact ⟨val, OverwritesAt.refl _ _⟩))
      rw [same', vars] at second
      exact execFieldStep permit (.refl _) second fun _ final _ => execBlock_nil k final

/-- The four characters of `bump` contain no method separator. -/
private theorem bumpFree : structFree pairs "bump" = true := by
  rw [structFree, findStruct_table]
  have name : calleeMethod "bump" = none := by
    have start : "bump".startsWith "~" = false := by
      rw [String.startsWith_string_eq_false_iff]
      decide
    simp only [calleeMethod, start, Bool.false_eq_true, ite_false, String.splitOn]
    rw [ite_eq_right (by decide)]
    iterate 4 rw [String.splitOnAux, ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [String.splitOnAux, ite_eq_left (by decide)]
    rfl
  rw [name]
  rfl

private theorem callerEntry (caller : FunDecl) (single : caller.params = [p]) :
    let s := funStart (program caller) caller .flow
    (∀ q ∈ caller.params, FieldParam (program caller) q) ∧ s.vars = [paramState p] ∧
      RefFacts.VarOrigins s.vars := by
  intro s
  have params : ∀ q ∈ caller.params, FieldParam (program caller) q := by
    intro q mem
    rw [single] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .inl ⟨.inr ⟨rfl, rfl⟩, passedByValue_mutable _ rfl⟩
  have entry : s.vars = [paramState p] := by
    change bodyStates caller = _
    rw [bodyStates_of_no_out caller (fun q mem => (params q mem).noOut), single]
    rfl
  refine ⟨params, entry, ?_⟩
  rw [entry]
  intro v mem
  obtain rfl := List.mem_singleton.mp mem
  exact fun os m sub tmp h => (paramState_notAlias _ os m sub tmp h).elim

private theorem chain (caller : FunDecl) {vars : List VarState} (entry : vars = [paramState p])
    (side name : Name) (first : fieldTy outerType side = some (.struct "Pair"))
    (second : fieldTy innerType name = some .int) :
    FieldSource (program caller) vars (.place (field side name)) (paramState p) .int := by
  have one := fieldOf_found (prog := program caller) (s := "Outer") (by rw [findStruct_table]; rfl) first
  have two := fieldOf_found (prog := program caller) (s := "Pair") (by rw [findStruct_table]; rfl) second
  refine .place (steps := [.field side, .field name]) (by rw [paramState_name]; rfl)
    (by rw [entry]; simp only [List.find?, paramState_name]; rfl)
    (.inr (.inr (paramState_mutable rfl))) (.inl ⟨"Outer", paramState_ty p⟩) ?_
  simp [paramState_ty, p, field, typeOfPath, one, two, Except.toOption]

/-- An accepted body copies between nested fields and then forwards
two siblings in the same cell. The callee's block is proved above. -/
private theorem relayBlock (ok : checkProgram pairs = .ok ()) (fuel : Nat) : FieldBlock pairs relay fuel := by
  obtain ⟨_, checked⟩ := accepted_fun_block (fd := relay) ok (.tail _ (.head _))
  obtain ⟨mid, step, rest⟩ := checkBlock_assignment (p := leftA) (e := .place rightB)
    (body := [.expr (.call "bump" args)]) checked
  obtain ⟨last, next, _⟩ := checkBlock_step rest
  obtain ⟨params, entry, origins⟩ := callerEntry relay rfl
  have target := chain relay entry "left" "a" (fieldTy_some.mpr rfl) (fieldTy_some.mpr rfl)
  have source := chain relay entry "right" "b" (fieldTy_some.mpr rfl) (fieldTy_some.mpr rfl)
  intro n _ m env cells frame
  have permit := cells.permissions (fd := relay) frame params
  refine ⟨true, mid.vars, fun _ => rfl, ?_⟩
  cases n with
  | zero => exact Executes.out _ _
  | succ n =>
    obtain ⟨less, _, first⟩ := checkedFieldCopy (fuel := n) ok target (name := "Outer")
      (paramState_ty p) (paramState_ordinary (prm := p) (.inr (.inr rfl))).2.2.2.2.1
      (fun _ eq => nomatch eq) origins source (.inl rfl) step frame permit
    refine execFieldStep permit less first ?_
    intro state frame permit
    cases n with
    | zero => exact Executes.out _ _
    | succ k =>
      have fields : ∀ arg ∈ args, ∃ v t, FieldSource pairs mid.vars arg v t := by
        intro arg mem
        simp [args] at mem
        have other := chain relay entry "left" "b" (fieldTy_some.mpr rfl) (fieldTy_some.mpr rfl)
        rcases mem with rfl | rfl
        · obtain ⟨w, seen⟩ := target.weaken less
          exact ⟨w, _, seen⟩
        · obtain ⟨w, seen⟩ := other.weaken less
          exact ⟨w, _, seen⟩
      obtain ⟨same, _, second⟩ := checkedFieldCall (fd := bump) (m := state)
        (s := {mid with changes := []}) ok bumpFree (findCallee_direct rfl) rfl fields bumpParams
        next frame permit (bumpBlock ok k)
      rw [same] at second
      exact execFieldStep permit (.refl _) second fun _ final _ => execBlock_nil k final

private def pair (x y : Int) : Value := .struct "Pair" [("a", .int x), ("b", .int y)]
private def machine : Machine :=
  ⟨#[.struct "Outer" [("left", pair 1 2), ("right", pair 3 4)]], #[], 100⟩
private def outer : Env := [("p", ⟨⟨0, []⟩, false, .struct "Outer", false⟩)]
private def run (body : List Stmt) (prog : Program := pairs) :=
  let (result, last) := (execBlock prog 100 false outer body).run machine
  (result.toOption.isSome, last.store[0]?)

#guard run [.assign leftA (.place rightB)] matches (true, some (.struct "Outer"
  [("left", .struct "Pair" [("a", .int 4), ("b", .int 2)]), ("right", .struct "Pair" [("a", .int 3), ("b", .int 4)])]))
#guard run relay.body matches (true, some (.struct "Outer"
  [("left", .struct "Pair" [("a", .int 7), ("b", .int 7)]), ("right", .struct "Pair" [("a", .int 3), ("b", .int 4)])]))

private def negated : Expr := .unary .neg (.place rightB)
private def change : FunDecl := {relay with body := [.assign leftA negated]}
private def negPairs := program change

#guard checkProgram negPairs matches .ok ()
#guard checkProgram (program {change with params := readOnlyRelay.params}) matches .error ⟨_, .immutablePlace _⟩
#guard run change.body negPairs matches (true, some (.struct "Outer"
  [("left", .struct "Pair" [("a", .int (-4)), ("b", .int 2)]),
    ("right", .struct "Pair" [("a", .int 3), ("b", .int 4)])]))

/-- The input machine and binding really do admit the mutable parameter. -/
private theorem inputCells : ParamCellsAt true negPairs change.params machine.store outer := by
  have full (x y : Int) : WholeValue negPairs (.struct "Pair") (pair x y) :=
    .struct (sd := innerType) (by rw [findStruct_table]; rfl)
      (.cons (.scalar (.int _)) (.cons (.scalar (.int _)) .nil))
  refine ⟨rfl, ?_, by simp [ParamsApart, change, relay, outer]⟩
  intro prm binding mem
  simp [change, relay, outer] at mem
  obtain ⟨rfl, rfl⟩ := mem
  exact ⟨rfl, ⟨0, []⟩, .struct "Outer" [("left", pair 1 2), ("right", pair 3 4)], rfl, rfl,
    .inl (.struct (sd := outerType) (by rw [findStruct_table]; rfl) (.cons (full _ _) (.cons (full _ _) .nil))),
    .inl rfl⟩

/-- Acceptance supplies the successful assignment check. The general
expression proof handles the negation of the nested mutable field,
with no hypothesis about calls or evaluation of the right-hand side. -/
private theorem negateStep (ok : checkProgram negPairs = .ok ()) (fuel : Nat) :
    ∃ after, Executes (execStmt negPairs fuel false outer (.assign leftA negated)) machine
      (ScopePostAt true (parameterWrites change.params outer) negPairs
        (funStart negPairs change .flow).vars after outer machine.store) := by
  obtain ⟨_, checked⟩ := accepted_fun_block (fd := change) ok (.tail _ (.head _))
  obtain ⟨_, step, _⟩ := checkBlock_assignment (p := leftA) (e := negated) (body := []) checked
  let s := funStart (program change) change .flow
  let P : List (Name × Ty) := [("p", .struct "Outer")]
  obtain ⟨params, entry, origins⟩ := callerEntry change rfl
  have frame := inputCells.frameOf (fd := change) .flow
    (by simp [change, relay, p]) (by simp [change, relay, p, StructBorrow])
    (accepted_params_distinct ok (.tail _ (.head _))) (by simp [NoDeinit, negPairs, program, innerType, outerType])
  have target := chain change entry "left" "a" (fieldTy_some.mpr rfl) (fieldTy_some.mpr rfl)
  have root : ReadableRoot P s.vars (.place rightB) := by
    rintro q x t v eq name decl found
    cases eq
    change some "p" = some x at name
    cases name
    change some (.struct "Outer") = some t at decl
    cases decl
    rw [entry] at found
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    exact ⟨paramState_ty p, .inr (paramState_mutable rfl), "Outer", paramState_ty p⟩
  have read : fieldRead negPairs P rightB = true := by
    have first : fieldTy outerType "right" = some (.struct "Pair") := fieldTy_some.mpr rfl
    have second : fieldTy innerType "b" = some .int := fieldTy_some.mpr rfl
    have one : findStruct negPairs "Outer" = some outerType := by rw [findStruct_table]; rfl
    have two : findStruct negPairs "Pair" = some innerType := by rw [findStruct_table]; rfl
    change (pathTy negPairs (.struct "Outer") rightB).any (fun u => u == .int || u == .bool) = true
    simp [pathTy, rightB, field, one, two, first, second]
  have reads : CheckReads (checkExpr negPairs negated) s (ScalarTypedAs negPairs (Strict s) s.vars negated) := by
    rw [checkExpr_asValue]
    exact scalarUnaryReads (P := P) false (by simpa [opExpr, rightB, field] using read)
      (fieldUse (Strict s) root read _ false none false)
  obtain ⟨_, _, runs⟩ := checkedTypedFieldAssignment (fuel := fuel) (m := machine) (P := P) ok target
    (name := "Outer") (paramState_ty p) (paramState_ordinary (prm := p) (.inr (.inr rfl))).2.2.2.2.1
    (fun _ eq => nomatch eq) (.inl rfl) origins (by simpa [opExpr, negated, rightB, field] using read)
    reads ⟨rfl, rfl⟩ step frame (inputCells.permissions (fd := change) frame params)
    (by
      constructor
      · intro _ _ _ site
        cases site with | unary inner => cases inner
      · intro _ _ _ _ site
        cases site with | unary inner => cases inner)
  exact ⟨_, runs⟩

end MojoGrimoireTest.Soundness.FieldBody
