import MojoGrimoire.Soundness.FieldExclusive
import MojoGrimoire.Soundness.StructArgument
import MojoGrimoire.Soundness.ScalarOrder

/-!
Direct arguments drawn from struct parameters, including the parameter
itself and copied scalar fields. Use the same argument checking induction
as ordinary calls. A borrow and a scalar load may start at the very same
field. Only the borrow arrives as a place at binding time.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The parameter takes a struct or scalar by reference, or reads a
scalar by value. Register-passable structs by value are excluded. -/
def FieldParam (prog : Program) (prm : Param) : Prop :=
  (StructBorrow true prm ∧ passedByValue prog prm = false) ∨
    prm.conv = .read ∧ (prm.ty = .int ∨ prm.ty = .bool)

/-- Field parameters have one of the two borrowing conventions, even
when a scalar is copied for a read. -/
theorem FieldParam.mode {prog prm} (param : FieldParam prog prm) :
    prm.conv = .read ∨ prm.conv = .mutable := by
  rcases param with ⟨kind, _⟩ | ⟨read, _⟩
  · exact kind.imp And.left And.right
  · exact .inl read

/-- No direct field argument supplies an output parameter. -/
theorem FieldParam.noOut {prog prm} (param : FieldParam prog prm) : prm.conv ≠ .out := by
  rcases param.mode with h | h <;> simp [h]

/-- A declared chain of fields from a direct struct variable. The
chain may be empty. A borrowed scalar parameter can itself be
forwarded again, including one bound to a field. -/
inductive FieldSource (prog : Program) (vars : List VarState) : Expr → VarState → Ty → Prop where
  | place {p : Place} {v : VarState} {steps : List Step} {t : Ty}
      (path : fieldSteps p = some (v.name, steps))
      (found : vars.find? (·.name == v.name) = some v)
      (access : ScalarAccess v.access)
      (source : (∃ S, v.ty = .struct S) ∨ v.access ≠ .owned ∧ (v.ty = .int ∨ v.ty = .bool))
      (typed : typeOfPath prog v.ty p = some t) : FieldSource prog vars (.place p) v t

/-- Checking an argument supplies its parameter type and, for a mutable
borrow, permission to write through its root. -/
def CheckedFieldArg (prog : Program) (vars : List VarState) (a : Expr) (prm : Param) : Prop :=
  FieldParam prog prm ∧ ∃ v, FieldSource prog vars a v prm.ty ∧
    (prm.conv = .mutable → v.access.canChange = true)

variable {prog : Program} {s : Check.State} {env : Env} {m : Machine} {building : Bool}
    {a : Expr} {prm : Param}

/-- The variable at the start of a field chain holds a whole value.
A borrowed scalar can also stand at the root of its own cell. -/
theorem fieldBasis {store : Array Value} {base : Ref} {v : VarState} {w : Value}
    (source : (∃ S, v.ty = .struct S) ∨ v.access ≠ .owned ∧ (v.ty = .int ∨ v.ty = .bool))
    (cell : base.path = [] ∧ ScalarCell v w ∨ BorrowCell true prog v w ∧ StructRoot store base) :
    WholeValue prog v.ty w ∧ (StructRoot store base ∨ base.path = [] ∧ ScalarValue v.ty w) := by
  rcases cell with ⟨atRoot, scalar⟩ | ⟨cell, root⟩
  · rcases source with ⟨S, ty⟩ | ⟨borrowed, ty⟩
    · have localTy := scalar.ty
      rw [ty] at localTy
      rcases localTy with (h | h) | ⟨_, h, _⟩ <;> cases h
    have value := ((scalar.borrowed borrowed).param prog).toScalar ty
    exact ⟨.scalar value, .inr ⟨atRoot, value⟩⟩
  · exact ⟨cell.whole, .inl root⟩

/-- Permission to borrow a field mutably comes from the same
mutability check as permission to borrow the variable itself. In the
caller's frame a whole value has no function fields, so no conversion
can change the names of a function type's parameters. -/
theorem checkFieldArg {v t} {store : Array Value}
    (frame : ScalarFrameAt true prog store s.vars env building) (source : FieldSource prog s.vars a v t)
    (param : FieldParam prog prm) (fit : Fit) (callee : Name) (load : ArgLoad) :
    CheckReads (checkArg prog fit callee prm load a) s (fun l =>
      CheckedFieldArg prog s.vars a prm ∧ l.1 = ScalarCheck.scalarPlaces a) := by
  cases source with
  | @place p v steps t path found access source typed =>
    have noConv : fnConverts t prm.ty = false := by
      obtain ⟨_, _, _, _, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) access
      obtain ⟨_, _, whole⟩ := (fieldBasis source cell).1.get (fieldPath_of_typeOf p steps _ path typed)
      cases whole with
      | scalar scalar => cases scalar <;> rfl
      | struct => rfl
    have read := readPlaceFields (s := s) found access.notAlias path typed
    have int := intElemBool_fields prog path
    rw [checkArg_place]
    apply CheckReads.bind (checkIndicesFields prog s path)
    intro _ _
    have finish (can : prm.conv = .mutable → v.access.canChange = true) :
        CheckReads (do expectArg fit prm.ty t; pure ([p], ← mark)) s (fun l =>
          CheckedFieldArg prog s.vars (.place p) prm ∧ l.1 = ScalarCheck.scalarPlaces (.place p)) := by
      apply CheckReads.bind (ScalarCheck.expectSame fit _ _ noConv)
      intro _ eq
      exact CheckReads.bind (ScalarCheck.markReads s) fun _ _ =>
        CheckReads.pure _ ⟨⟨param, v, .place path found access source (eq ▸ typed), can⟩, rfl⟩
    rcases param.mode with ro | writable
    · simp only [ro, passPlace_read, bind_assoc]
      apply CheckReads.bind read
      rintro _ rfl
      exact finish (by simp [ro])
    · simp only [writable, int, pure_bind, passPlace_mutable, Bool.false_eq_true, ite_false, bind_assoc]
      apply CheckReads.bind read
      rintro _ rfl
      apply CheckReads.bind (ScalarCheck.requireMutableReads p fit s)
      intro _ can
      exact finish fun _ => can v (by rw [(splitPlace_fields path).1]; exact found)

/-- Each checked field produces a pending argument which loads to its
parameter type. Only a borrow contributes to the exclusivity premise. -/
structure PreparedField (prog : Program) (vars : List VarState) (env : Env)
    (store : Array Value) (a : Expr) (prm : Param) (p : Pending) : Prop where
  loads : PendingLoads store p
  typed : ArgAt prog env store prm (pendingValue store p) true
  copied : ∀ v, pendingValue store p = .value v → prm.conv = .read
  origin : ∀ r, pendingValue store p = .place r → FieldOrigin prog vars env (a, prm) r
  direct : ∀ rest, tempLocs (pendingValue store p :: rest) = tempLocs rest

/-- A direct argument starts from a complete borrowed part. The
part lies in a struct cell or is itself a scalar cell. -/
theorem fieldBase {vars} {v : VarState} {store}
    (frame : ScalarFrameAt true prog store vars env building)
    (found : vars.find? (·.name == v.name) = some v) (access : ScalarAccess v.access)
    (source : (∃ S, v.ty = .struct S) ∨ v.access ≠ .owned ∧ (v.ty = .int ∨ v.ty = .bool)) :
    ∃ base w, env.lookup v.name = some (partBinding base v) ∧ partAt store base = some w ∧
      v.access ≠ .owned ∧ WholeValue prog v.ty w ∧
      (StructRoot store base ∨ base.path = [] ∧ ScalarValue v.ty w) := by
  obtain ⟨base, w, lookup, held, cell⟩ := frame.lookupAny (List.mem_of_find?_eq_some found) access
  refine ⟨base, w, lookup, held, ?_, fieldBasis source cell⟩
  rcases cell with ⟨_, scalar⟩ | ⟨cell, _⟩
  · rcases source with ⟨S, ty⟩ | ⟨borrowed, _⟩
    · have localTy := scalar.ty
      rw [ty] at localTy
      rcases localTy with (h | h) | ⟨_, h, _⟩ <;> cases h
    exact borrowed
  · exact cell.free

/-- Locate a field relative to the binding, preserving the caller's
machine. A copied scalar remains a delayed load of that very field. -/
theorem CheckedFieldArg.prepare {vars} (h : CheckedFieldArg prog vars a prm)
    (frame : ScalarFrameAt true prog m.store vars env building) (fuel : Nat)
    (result copyResult : Expr → EvalM Result) :
    RunsAs (do
      let p ← prepareArg prog (placeRef prog fuel env) (evalOperand prog fuel env) result copyResult prm a
      intElemArg prog env prm a p) m
      (fun p after => after = m ∧ PreparedField prog vars env m.store a prm p) := by
  obtain ⟨param, v, source, change⟩ := h
  cases source with
  | @place p v steps _ path found access source typed =>
    obtain ⟨base, w, lookup, held, -, basis⟩ := fieldBase frame found access source
    have declared := fieldPath_of_typeOf p steps _ path typed
    obtain ⟨part, get, whole⟩ := basis.1.get declared
    obtain ⟨c, slot, inner⟩ := Option.bind_eq_some_iff.mp held
    let r : Ref := ⟨base.loc, base.path ++ steps⟩
    have atPart : c.get r.path = some part := by simp [r, Value.get_append, inner, get]
    have noIndex : ∀ q, Expr.place p = .place q → intElemAt prog env q = false := by
      rintro q hq
      cases hq
      cases p <;> first | rfl | simp [fieldSteps] at path
    rcases param with ⟨kind, borrow⟩ | ⟨read, scalar⟩
    · have mode : prm.conv = .read ∨ prm.conv = .mutable := kind.imp And.left And.right
      have prep : ReadOnly (prepareArg prog (placeRef prog fuel env) (evalOperand prog fuel env)
          result copyResult prm (.place p)) m (.arg (.place r)) := by
        rcases mode with eq | eq <;> simp only [prepareArg, eq, borrow, Bool.false_eq_true, ite_false]
        all_goals exact (placeRef_fields lookup m p steps fuel path).bind (ReadOnly.pure _ _)
      apply prep.bindRuns
      rw [intElemArg_eq_pure _ _ _ _ _ noIndex]
      refine RunsAs.pure ⟨rfl, trivial, ?_, by simp [pendingValue],
        fun _ eq => by cases eq; exact .direct path found access lookup mode borrow change, fun _ => rfl⟩
      change ArgAt prog env m.store prm (.place r) true
      rcases basis.2 with root | ⟨atRoot, scalar⟩
      · exact .inr (.inl ⟨kind, ⟨_, lookup_mem lookup, rfl, ⟨steps, rfl⟩⟩, root, part,
          Option.bind_eq_some_iff.mpr ⟨_, slot, atPart⟩, whole⟩)
      have empty : steps = [] ∧ v.ty = prm.ty := by
        generalize v.ty = t at declared scalar ⊢
        cases declared with
        | nil => exact ⟨rfl, rfl⟩
        | field => cases scalar
      rw [empty.2] at scalar
      have writable := kind.resolve_left fun ⟨_, S, ty⟩ => by rw [ty] at scalar; cases scalar
      exact .inl ⟨writable.2, by simp [r, atRoot, empty.1],
        ⟨_, lookup_mem lookup, rfl⟩, w, by rw [atRoot] at inner; cases inner; exact slot, scalar⟩
    · have byValue : passedByValue prog prm = true := by
        exact (Check.passedByValue_read prog read).trans (Check.byValueIn_scalar prog (scalar.imp_right Or.inl))
      have operand : ReadOnly (evalOperand prog fuel env (.place p)) m (.loc r) := by
        cases fuel with
        | zero => exact ReadOnly.out _ _
        | succ n =>
          simp only [evalOperand]
          exact ((placeRef_fields (prog := prog) lookup m p steps n path).bind (ReadOnly.pure (Operand.loc _) m)).nested 1
      have load : OperandAt m.store prm.ty (.loc r) := .loc slot atPart (whole.toScalar scalar)
      simp only [prepareArg, read, byValue, ite_true, bind_assoc, pure_bind]
      exact operand.bindRuns (RunsAs.pure ⟨rfl, ⟨_, load, scalar⟩, load.value scalar,
        fun _ _ => read, by simp [pendingValue], fun _ => rfl⟩)

/-- Evaluating a list of direct arguments preserves the order of the
actual paths even across intervening scalar copies. -/
theorem evalArgs_fields {vars} (frame : ScalarFrameAt true prog m.store vars env building) :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat),
      args.length = params.length →
      (∀ a p, (a, p) ∈ args.zip params → CheckedFieldArg prog vars a p) →
      RunsAs (evalArgs prog fuel env params args acc) m (fun ps after => after = m ∧ ∃ more : List Pending,
        let actual := more.map (pendingValue m.store)
        ps = acc.reverse ++ more ∧ actual.length = params.length ∧
        (∀ p ∈ more, PendingLoads m.store p) ∧ tempLocs actual = [] ∧
        (∀ prm a, (prm, a) ∈ params.zip actual →
          ArgAt prog env m.store prm a true ∧ (∀ v, a = .value v → prm.conv = .read)) ∧
        ∀ a p r, ((a, p), .place r) ∈ (args.zip params).zip actual → FieldOrigin prog vars env (a, p) r)
  | _, _, _, 0, _, _ => fun _ => True.intro
  | [], [], _, _ + 1, _, _ => argsDone ⟨rfl, [], by simp, rfl, by simp, rfl, by simp, by simp⟩
  | [], _ :: _, _, _ + 1, len, _ | _ :: _, [], _, _ + 1, len, _ => by simp at len
  | prm :: tail, a :: rest, acc, n + 1, len, typed => by
    refine argsOrder ((typed a prm (.head _)).prepare frame n _ _) ?_
    rintro p after ⟨same, ready⟩
    subst after
    refine (evalArgs_fields frame tail rest (p :: acc) n (by simpa using len)
      (fun b q mem => typed b q (.tail _ mem))).weaken ?_
    rintro ps machine ⟨same, more, rfl, length, loads, noTemps, values, origins⟩
    refine ⟨same, p :: more, by simp, by simp only [List.map_cons, List.length_cons, length],
      ?_, ?_, ?_, ?_⟩
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ready.loads
      · exact loads _ mem
    · rw [List.map_cons, ready.direct, noTemps]
    · intro q b mem
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact ⟨ready.typed, ready.copied⟩
      · exact values _ _ mem
    · intro b q r mem
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨⟨rfl, rfl⟩, eq⟩ | mem
      · exact ready.origin _ eq.symm
      · exact origins _ _ _ mem

/-- The bindings supplied to the body of a call. A fresh copy can
only be a read. Each borrow still has its exact source, type and
reference in the caller's store. -/
structure FieldBindings (prog : Program) (vars : List VarState) (env : Env) (base : Array Value)
    (args : List Expr) (params : List Param) (inner : Env) (store : Array Value) : Prop where
  cells : ParamCellsAt true prog params store inner
  grown : Overwrites [] base store
  sources : ∀ q b, (q, b) ∈ params.zip inner →
    (q.conv = .read ∧ base.size ≤ b.2.ref.loc) ∨
    (∃ a, (a, q) ∈ args.zip params ∧ FieldOrigin prog vars env (a, q) b.2.ref ∧
      ArgAt prog env base q (.place b.2.ref) true)

/-- A validated direct call determines the types and permissions
at each position as well as the exclusivity of its locations. -/
theorem checkedFieldArgs {sig : Signature} {callee : Name} {args : List Expr}
    {asRef late arg : Bool} {target : Option Place} {t : Ty}
    {out : Check.State} {store : Array Value}
    (frame : ScalarFrameAt true prog store s.vars env building)
    (fields : ∀ a ∈ args, ∃ v t, FieldSource prog s.vars a v t)
    (each : ∀ p ∈ sig.params, FieldParam prog p)
    (resolve : callSig prog callee = .ok sig)
    (checked : (checkExprAs prog asRef (.call callee args) late target arg).run s = .ok (t, out)) :
    args.length = sig.params.length ∧
    (∀ a p, (a, p) ∈ args.zip sig.params → CheckedFieldArg prog s.vars a p) ∧
    ∃ locs mid, (locationArgs prog sig.params args).run s = .ok (locs, s) ∧
      (checkExclusive locs).run mid = .ok ((), mid) := by
  obtain ⟨_, fit, marks, mid, located, ok, exclusive⟩ := checkExprAs_arguments resolve checked
  have check := ScalarCheck.checkedPlaces (prog := prog) (s := s) (CheckedFieldArg prog s.vars)
    fit callee .call sig.params.length args.length sig.params args
  have bare : ∀ a ∈ args, ∀ inner pre early post, a ≠ .withDrops inner pre early post := by
    rintro a mem inner pre early post rfl
    obtain ⟨v, t, h⟩ := fields _ mem
    cases h
  have single : ∀ a p, (a, p) ∈ args.zip sig.params → CheckReads (checkArg prog fit callee p .call a) s
      (fun l => CheckedFieldArg prog s.vars a p ∧ l.1 = ScalarCheck.scalarPlaces a) := by
    intro a p mem
    obtain ⟨ha, hp⟩ := List.of_mem_zip mem
    obtain ⟨_, _, source⟩ := fields a ha
    exact checkFieldArg frame source (each p hp) fit callee .call
  obtain ⟨-, len, typed, -⟩ := check bare single s.changes marks mid ok
  exact ⟨len, typed, _, _, located, exclusive⟩

/-- The argument stage shared by binding alone and running a call.
This supplies the binding step at the fuel the call chooses. -/
theorem prepareCheckedFields {sig : Signature} {callee : Name} {args : List Expr}
    {asRef late arg : Bool} {target : Option Place} {t : Ty}
    {out : Check.State} {fuel : Nat}
    (frame : ScalarFrameAt true prog m.store s.vars env building)
    (fields : ∀ a ∈ args, ∃ v t, FieldSource prog s.vars a v t)
    (each : ∀ p ∈ sig.params, FieldParam prog p)
    (resolve : callSig prog callee = .ok sig)
    (checked : (checkExprAs prog asRef (.call callee args) late target arg).run s = .ok (t, out)) :
    RunsAs (evalArgs prog fuel env sig.params args) m (fun ps after =>
      after = m ∧ (∀ p ∈ ps, PendingLoads m.store p) ∧ tempLocs (ps.map (pendingValue m.store)) = [] ∧
      ∀ bindFuel, Executes (bindParams prog bindFuel sig.params (ps.map (pendingValue m.store))) m
        (FieldBindings prog s.vars env m.store args sig.params)) := by
  obtain ⟨len, typed, _, _, located, exclusive⟩ := checkedFieldArgs frame fields each resolve checked
  refine (evalArgs_fields frame sig.params args [] fuel len typed).weaken ?_
  rintro ps after ⟨same, more, rfl, length, loads, noTemps, values, origins⟩
  subst after
  have apart := PlacesApart.ofChecked located exclusive frame.apart len origins
  refine ⟨rfl, loads, noTemps, fun bindFuel => ?_⟩
  refine (bindParams_scalar bindFuel m (fun p mem => (each p mem).noOut) length
    (fun q x mem => (values q x mem).1) apart
    (by rw [noTemps]; exact .nil) (by simp [noTemps])).weaken ?_
  rintro inner last ⟨cells, grown, bound, -⟩
  refine ⟨cells, grown, ?_⟩
  intro q b mem
  rcases bound q b mem with ⟨fresh, v, passed⟩ | ⟨temp, -⟩ | ⟨place, -⟩
  · exact .inl ⟨(values _ _ passed).2 _ rfl, fresh⟩
  · simp [noTemps] at temp
  · obtain ⟨a, pair, atArg⟩ := argumentAt len place
    exact .inr ⟨a, pair, origins _ _ _ atArg, (values _ _ place).1⟩

/-- When a call on direct fields validates, reading and binding
its arguments gives valid parameter cells. Only copies may allocate,
and no existing cell changes during binding. -/
theorem bindCheckedFields {sig : Signature} {callee : Name} {args : List Expr}
    {asRef late arg : Bool} {target : Option Place} {t : Ty}
    {out : Check.State} {fuel bindFuel : Nat}
    (frame : ScalarFrameAt true prog m.store s.vars env building)
    (fields : ∀ a ∈ args, ∃ v t, FieldSource prog s.vars a v t)
    (each : ∀ p ∈ sig.params, FieldParam prog p)
    (resolve : callSig prog callee = .ok sig)
    (checked : (checkExprAs prog asRef (.call callee args) late target arg).run s = .ok (t, out)) :
    Executes (do
      let ps ← evalArgs prog fuel env sig.params args
      let actual ← loadArgs prog fuel env ps
      bindParams prog bindFuel sig.params actual) m
      (fun inner store => ParamCellsAt true prog sig.params store inner ∧ Overwrites [] m.store store ∧
        ∀ q b, (q, b) ∈ sig.params.zip inner → b.2.ref.loc < m.store.size →
          ∃ a, (a, q) ∈ args.zip sig.params ∧ FieldOrigin prog s.vars env (a, q) b.2.ref) := by
  refine RunsAs.executes ((prepareCheckedFields frame fields each resolve checked).bind ?_)
  rintro ps after ⟨same, loads, -, bind⟩
  subst after
  refine (loadArgs_loads loads prog fuel env).bindRuns ((bind bindFuel).runs.weaken ?_)
  intro inner last bound
  refine ⟨bound.cells, bound.grown, ?_⟩
  intro q b mem old
  rcases bound.sources q b mem with ⟨-, fresh⟩ | ⟨a, pair, origin, -⟩
  · exact absurd fresh (Nat.not_le.mpr old)
  · exact ⟨a, pair, origin⟩

end MojoGrimoire.Soundness
