import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.LoadFirst

/-!
The arguments of a call to a function with scalar parameters. Each
argument is evaluated in order: one passed `var` is copied, its place
located or its value computed, and one passed `read` is a place located
or a value computed. Once every argument is evaluated, each is read into
a value, the copies into `var` parameters first; every read is read-only,
so the values do not depend on that order (`MojoGrimoire.Soundness.LoadFirst`).
Binding the parameters allocates a cell of its own for each value.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An argument for a parameter of the scalar type `t`, evaluated but not
yet read: an operand of the type, copied into a `var` parameter or read
for a `read` one, or a value of the type. -/
def PendingAt (store : Array Value) (t : Ty) : Pending → Prop
  | .copy o | .load o => OperandAt store t o
  | .arg (.value v) => ScalarValue t v
  | _ => False

/-- An evaluated argument keeps its type in a store that extends its own. -/
theorem PendingAt.extend {store store' t p} (h : PendingAt store t p) (ext : Extends store store') :
    PendingAt store' t p := by
  match p, h with
  | .copy _, h | .load _, h => exact OperandAt.extend h ext
  | .arg (.value _), h => exact h

/-- An evaluated scalar argument is a copy, a load or a value. -/
theorem PendingAt.shape {store t p} (h : PendingAt store t p) :
    (∃ o, p = .copy o) ∨ (∃ o, p = .load o) ∨ ∃ v, p = .arg (.value v) := by
  match p, h with
  | .copy o, _ => exact .inl ⟨o, rfl⟩
  | .load o, _ => exact .inr (.inl ⟨o, rfl⟩)
  | .arg (.value v), _ => exact .inr (.inr ⟨v, rfl⟩)

/-- An evaluated scalar argument is read in the first pass or the last. -/
theorem PendingAt.rank {store t p} (h : PendingAt store t p) : p.rank ≤ 2 := by
  match p, h with
  | .copy _, _ => simp only [Pending.rank]; split <;> omega
  | .load _, h => have := OperandAt.rank h; simp only [Pending.rank]; omega
  | .arg (.value _), _ => simp [Pending.rank]

/-- The value that reading the operand `o` gives from `store`. -/
def operandValue (store : Array Value) : Operand → Value
  | .val v => v
  | .loc r => (store[r.loc]?).getD .none
  | _ => .none

/-- The value that reading the evaluated argument `p` gives from `store`. -/
def pendingValue (store : Array Value) : Pending → Arg
  | .arg a => a
  | .copy o | .load o => .value (operandValue store o)
  | _ => .value .none

/-- An operand of a scalar type is read, read-only, as the value it holds,
which has the type. -/
theorem OperandAt.loadExact {m : Machine} {t o} (h : OperandAt m.store t o)
    (scalar : t = .int ∨ t = .bool) (prog : Program) (fuel : Nat) (env : Env) :
    ReadOnly (loadOperand prog fuel env o) m (operandValue m.store o) ∧
      ScalarValue t (operandValue m.store o) := by
  cases h with
  | val typed =>
    refine ⟨?_, typed.scalar scalar⟩
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (ReadOnly.pure _ m).nested 1
  | loc slot typed =>
    simp only [operandValue, slot, Option.getD_some]
    refine ⟨?_, typed⟩
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (readRoot slot typed).nested 1

/-- Reading an evaluated scalar argument is read-only and gives a value of
its type. -/
theorem loadArg_scalar {prog : Program} {fuel : Nat} {env : Env} {m : Machine} {t : Ty} {p : Pending}
    (pending : PendingAt m.store t p) (scalar : t = .int ∨ t = .bool) :
    ReadOnly (loadArg prog fuel env p) m (pendingValue m.store p) ∧
      ∃ v, pendingValue m.store p = .value v ∧ ScalarValue t v := by
  cases fuel with
  | zero =>
    match p, pending with
    | .arg (.value v), typed => exact ⟨ReadOnly.out _ _, v, rfl, typed⟩
    | .copy o, h | .load o, h => exact ⟨ReadOnly.out _ _, _, rfl, (h.loadExact scalar prog 0 env).2⟩
  | succ n =>
    match p, pending with
    | .arg (.value v), typed => exact ⟨(ReadOnly.pure _ m).nested 1, v, rfl, typed⟩
    | .copy o, h | .load o, h =>
      have read := h.loadExact scalar prog n env
      exact ⟨(read.1.bind (ReadOnly.pure (Arg.value (operandValue m.store o)) m)).nested 1, _, rfl,
        read.2⟩

/-- Reading the evaluated arguments of a call to a function with scalar
parameters changes nothing, and gives a value of each parameter's type. -/
theorem loadArgs_scalar {prog : Program} {fuel : Nat} {env : Env} {m : Machine} {params : List Param}
    {ps : List Pending} (scalar : ∀ prm ∈ params, scalarParam prm = true)
    (length : ps.length = params.length)
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt m.store prm.ty p) :
    Executes (loadArgs prog fuel env ps) m (fun as store => store = m.store ∧
      as.length = params.length ∧
      ∀ prm a, (prm, a) ∈ params.zip as → ∃ v, a = .value v ∧ ScalarValue prm.ty v) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have typeOf (prm : Param) (mem : prm ∈ params) : prm.ty = .int ∨ prm.ty = .bool :=
      (scalarParam_parts (scalar prm mem)).2
    have each (p) (mem : p ∈ ps) : ∃ prm, (prm, p) ∈ params.zip ps := exists_zip_of_mem length mem
    have read : ReadOnly (loadArgs prog (n + 1) env ps) m (ps.map (pendingValue m.store)) := by
      refine (loadFirst_read Pending.rank (loadArg prog n env) _ ps m (fun p mem => ?_)
        (fun p mem => ?_)).nested 1
      · obtain ⟨prm, hp⟩ := each p mem
        exact (loadArg_scalar (pending prm p hp) (typeOf prm (List.of_mem_zip hp).1)).1
      · obtain ⟨prm, hp⟩ := each p mem
        exact (pending prm p hp).rank
    refine read.executes.weaken ?_
    rintro as store ⟨rfl, same⟩
    refine ⟨same, by simp [length], fun prm a mem => ?_⟩
    rw [List.zip_map_right, List.mem_map] at mem
    obtain ⟨⟨q, p⟩, hp, eq⟩ := mem
    simp only [Prod.map, id, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact (loadArg_scalar (prog := prog) (fuel := n) (env := env) (pending q p hp)
      (typeOf q (List.of_mem_zip hp).1)).2

/-- The interpreter allocates a new cell exactly after the previous store. -/
theorem allocRoot (w : Value) (m : Machine) :
    Executes (alloc w) m (fun r store => r = ⟨m.store.size, []⟩ ∧ store = m.store.push w) :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- Binding scalar parameters to values of their types gives each a new
cell of its own, past every cell of the store it starts from. -/
theorem bindParams_scalar : ∀ {params : List Param} {as : List Arg} (m : Machine),
    as.length = params.length →
    (∀ prm a, (prm, a) ∈ params.zip as → ∃ v, a = .value v ∧ ScalarValue prm.ty v) →
    Executes (bindParams params as) m (fun env store => ParamCells params store env ∧
      Extends m.store store ∧ ∀ b ∈ env, m.store.size ≤ b.2.ref.loc)
  | [], [], m, _, _ => Executes.pure ⟨ParamCells.nil _, Extends.refl _, by simp⟩
  | [], _ :: _, _, length, _ | _ :: _, [], _, length, _ => by simp at length
  | prm :: prms, a :: as, m, length, typed => by
    obtain ⟨v, rfl, hv⟩ := typed prm a (by simp)
    rw [bindParams]
    apply (bindParams_scalar m (by simpa using length)
      fun q b mem => typed q b (List.mem_cons_of_mem _ mem)).bind
    rintro rest state ⟨cells, grown, past⟩
    apply (allocRoot v state).bind
    rintro _ last ⟨rfl, pushed⟩
    refine Executes.pure ⟨⟨by simpa using cells.length, fun q b mem => ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact ⟨rfl, _, v, rfl, by simp [pushed], hv⟩
      · obtain ⟨name, loc, w, binding, slot, typed⟩ := cells.cells q b mem
        refine ⟨name, loc, w, binding, ?_, typed⟩
        have ne := Nat.ne_of_lt (getElem?_eq_some_iff.mp slot).choose
        rw [pushed, Array.getElem?_push]
        simp [ne, slot]
    · refine List.pairwise_cons.mpr ⟨fun b mem => ?_, cells.apart⟩
      obtain ⟨q, hq⟩ := exists_zip_of_mem cells.length mem
      obtain ⟨-, loc, w, binding, slot, -⟩ := cells.cells q b hq
      have lt := (getElem?_eq_some_iff.mp slot).choose
      simp only [binding]
      omega
    · rw [pushed]
      exact grown.trans ⟨by simp, fun i lt => by simp [Array.getElem?_push, Nat.ne_of_lt lt]⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact grown.size
      · exact past b mem

/-- With no structs, no operand is a subscript read late. -/
theorem lateCall_nil {prog : Program} (noStructs : prog.structs = []) (a : Expr) :
    Interp.lateCall prog a = none := by
  unfold Interp.lateCall
  split <;> simp [lateGetter_nil noStructs]

/-- With no structs, no operand is a test that copies it into a `var self`. -/
theorem copiedTest_nil {prog : Program} (noStructs : prog.structs = []) (e : Expr) :
    copiedTest prog e = none := by
  unfold copiedTest
  cases boolTest e with
  | none => rfl
  | some p => simp [findStruct_nil noStructs]

/-- Evaluating a scalar argument for a scalar parameter, without reading
it, gives an operand or a value of the parameter's type, and keeps every
cell of the store. -/
theorem prepareArg_scalar {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (noStructs : prog.structs = []) (param : scalarParam prm = true) (scalarA : scalarExpr a = true)
    (runs : ScalarRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame m.store vars env) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt store prm.ty p ∧ Extends m.store store) := by
  have run := runs n m calls frame
  have byValue := passedByValue_scalar (prog := prog) param
  have scalarTy := (scalarParam_parts param).2
  have viaResult : Executes (evalResult prog n env a) m
      (fun r store => Returns prm.ty r ∧ Extends m.store store) := run.result
  rcases (scalarParam_parts param).1 with conv | conv
  · unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [byValue, ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown⟩
    all_goals first
      | (simp [scalarExpr] at scalarA; done)
      | (simp only [lateCall_nil noStructs]
         refine viaResult.bind ?_
         rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
         simp only [byValue, ite_true]
         exact Executes.pure ⟨hv.scalar scalarTy, grown⟩)
  · unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown⟩
    all_goals first
      | (simp [scalarExpr] at scalarA; done)
      | (simp only [lateCall_nil noStructs, Option.isSome_none, Bool.false_eq_true, ite_false]
         cases n with
         | zero => exact Executes.bind (Executes.out m (fun _ _ => False)) fun _ _ h => h.elim
         | succ k =>
           refine ((runs k m (calls.mono (Nat.le_succ k)) frame).result).bind ?_
           rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
           exact Executes.pure ⟨OperandAt.val hv, grown⟩)

/-- The arguments `args` of a call of `fd`: one for each parameter, each a
scalar expression that runs at its parameter's type. -/
structure ArgsRun (prog : Program) (vars : List VarState) (env : Env) (fd : FunDecl)
    (args : List Expr) : Prop where
  arity : args.length = fd.params.length
  scalar : ∀ a ∈ args, scalarExpr a = true
  runs : ∀ a prm, (a, prm) ∈ args.zip fd.params → ScalarRuns prog vars env a prm.ty

/-- Evaluating the scalar arguments of a call to a function with scalar
parameters, without reading them, gives for each parameter an operand or
a value of its type, after the ones evaluated before, and keeps every
cell of the store. -/
theorem evalArgs_scalar {prog : Program} {vars : List VarState} {env : Env}
    (noStructs : prog.structs = []) :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat) (m : Machine),
      (∀ prm ∈ params, scalarParam prm = true) → args.length = params.length →
      (∀ a ∈ args, scalarExpr a = true) →
      (∀ a prm, (a, prm) ∈ args.zip params → ScalarRuns prog vars env a prm.ty) →
      SafeCalls prog fuel → ScalarFrame m.store vars env →
      Executes (evalArgs prog fuel env params args acc) m (fun ps store => ∃ new,
        ps = acc.reverse ++ new ∧ new.length = params.length ∧
        (∀ prm p, (prm, p) ∈ params.zip new → PendingAt store prm.ty p) ∧ Extends m.store store)
  | _, _, _, 0, _, _, _, _, _, _, _ => Executes.out _ _
  | [], [], acc, n + 1, m, _, _, _, _, _, _ =>
    (Executes.pure ⟨[], by simp, rfl, by simp, Extends.refl _⟩).nested 1
  | [], _ :: _, _, _ + 1, _, _, length, _, _, _, _ | _ :: _, [], _, _ + 1, _, _, length, _, _, _, _ => by
    simp at length
  | prm :: tail, a :: rest, acc, n + 1, m, scalar, length, scalarArgs, runs, calls, frame => by
    rw [evalArgs]
    have here := prepareArg_scalar noStructs (scalar prm (.head _)) (scalarArgs a (.head _))
      (runs a prm (by simp)) n m (calls.mono (Nat.le_succ n)) frame
    apply (here.nested 1).bind
    rintro p s ⟨pending, grown⟩
    apply (evalArgs_scalar noStructs tail rest (p :: acc) n s (fun q mem => scalar q (.tail _ mem))
      (by simpa using length) (fun b mem => scalarArgs b (.tail _ mem))
      (fun b q mem => runs b q (by simp [mem])) (calls.mono (Nat.le_succ n)) (frame.extend grown)).weaken
    rintro ps store ⟨new, rfl, len, typed, later⟩
    refine ⟨p :: new, by simp, by simp [len], fun q b mem => ?_, grown.trans later⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact pending.extend later
    · exact typed q b mem

end MojoGrimoire.Soundness
