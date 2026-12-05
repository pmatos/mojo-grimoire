import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.LoadFirst

/-!
The arguments of a call to a function with scalar parameters. Each
argument is evaluated in order: one passed `var` is copied, its place
located or its value computed, one passed `read` is a place located or a
value computed, and one passed `mut`, a variable, is located: the callee
gets the caller's own cell. Once every argument is evaluated, each is read
into a value, the copies into `var` parameters first; every read is
read-only, so the values do not depend on that order
(`MojoGrimoire.Soundness.LoadFirst`). A later argument may call a function
that overwrites the cell of a variable located before it, with a scalar of
the same type.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An argument for the parameter `prm`, evaluated but not yet read: an
operand of the parameter's type, copied into a `var` parameter or read for
a `read` one, a value of the type, or, for a `mut` parameter, the root of
the cell of a variable of `env` that holds a scalar of the type. -/
def PendingAt (env : Env) (store : Array Value) (prm : Param) : Pending → Prop
  | .copy o | .load o => OperandAt store prm.ty o
  | .arg (.value v) => ScalarValue prm.ty v
  | .arg (.place r) => prm.conv = .mutable ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref.loc = r.loc) ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w
  | _ => False

/-- An evaluated argument keeps its type in a store that overwrites its own. -/
theorem PendingAt.overwrite {env outer store store' prm p} (h : PendingAt env store prm p)
    (ext : Overwrites outer store store') : PendingAt env store' prm p := by
  match p, h with
  | .copy _, h | .load _, h => exact OperandAt.overwrite h ext
  | .arg (.value _), h => exact h
  | .arg (.place _), ⟨conv, path, named, w, slot, typed⟩ =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact ⟨conv, path, named, w', slot', typed'⟩

/-- An evaluated scalar argument is a copy, a load, a value or a place. -/
theorem PendingAt.shape {env store prm p} (h : PendingAt env store prm p) :
    (∃ o, p = .copy o) ∨ (∃ o, p = .load o) ∨ (∃ v, p = .arg (.value v)) ∨ ∃ r, p = .arg (.place r) := by
  match p, h with
  | .copy o, _ => exact .inl ⟨o, rfl⟩
  | .load o, _ => exact .inr (.inl ⟨o, rfl⟩)
  | .arg (.value v), _ => exact .inr (.inr (.inl ⟨v, rfl⟩))
  | .arg (.place r), _ => exact .inr (.inr (.inr ⟨r, rfl⟩))

/-- An evaluated scalar argument is read in one of the passes. -/
theorem PendingAt.rank {env store prm p} (h : PendingAt env store prm p) : p.rank ≤ 2 := by
  match p, h with
  | .copy _, _ => simp only [Pending.rank]; split <;> omega
  | .load _, h => have := OperandAt.rank h; simp only [Pending.rank]; omega
  | .arg (.value _), _ | .arg (.place _), _ => simp [Pending.rank]

/-- An argument for the parameter `prm` as the call receives it: a value
of the parameter's type, or, for a `mut` parameter, the root of the cell
of a variable of `env` that holds a scalar of the type. -/
def ArgAt (env : Env) (store : Array Value) (prm : Param) : Arg → Prop
  | .value v => ScalarValue prm.ty v
  | .place r => prm.conv = .mutable ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref.loc = r.loc) ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w
  | .temp _ => False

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

/-- Reading an evaluated scalar argument is read-only and gives an
argument of its parameter. -/
theorem loadArg_scalar {prog : Program} {fuel : Nat} {env : Env} {m : Machine} {prm : Param}
    {p : Pending} (pending : PendingAt env m.store prm p) (scalar : prm.ty = .int ∨ prm.ty = .bool) :
    ReadOnly (loadArg prog fuel env p) m (pendingValue m.store p) ∧
      ArgAt env m.store prm (pendingValue m.store p) := by
  cases fuel with
  | zero =>
    match p, pending with
    | .arg (.value v), typed => exact ⟨ReadOnly.out _ _, typed⟩
    | .arg (.place r), h => exact ⟨ReadOnly.out _ _, h⟩
    | .copy o, h | .load o, h => exact ⟨ReadOnly.out _ _, (h.loadExact scalar prog 0 env).2⟩
  | succ n =>
    match p, pending with
    | .arg (.value v), typed => exact ⟨(ReadOnly.pure _ m).nested 1, typed⟩
    | .arg (.place r), h => exact ⟨(ReadOnly.pure _ m).nested 1, h⟩
    | .copy o, h | .load o, h =>
      have read := h.loadExact scalar prog n env
      exact ⟨(read.1.bind (ReadOnly.pure (Arg.value (operandValue m.store o)) m)).nested 1, read.2⟩

/-- Reading the evaluated arguments of a call to a function with scalar
parameters changes nothing, and gives an argument of each parameter. -/
theorem loadArgs_scalar {prog : Program} {fuel : Nat} {env : Env} {m : Machine} {params : List Param}
    {ps : List Pending} (scalar : ∀ prm ∈ params, scalarParam prm = true)
    (length : ps.length = params.length)
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt env m.store prm p) :
    Executes (loadArgs prog fuel env ps) m (fun as store => store = m.store ∧
      as = ps.map (pendingValue m.store) ∧ as.length = params.length ∧
      ∀ prm a, (prm, a) ∈ params.zip as → ArgAt env m.store prm a) := by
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
    refine ⟨same, rfl, by simp [length], fun prm a mem => ?_⟩
    rw [List.zip_map_right, List.mem_map] at mem
    obtain ⟨⟨q, p⟩, hp, eq⟩ := mem
    simp only [Prod.map, id, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact (loadArg_scalar (prog := prog) (fuel := n) (pending q p hp)
      (typeOf q (List.of_mem_zip hp).1)).2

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

/-- The cell that the environment `env` binds to the name `x`. -/
def cellOf (env : Env) (x : Name) : Nat := ((env.lookup x).map (·.ref.loc)).getD 0

/-- The cells that the evaluated arguments `ps` pass by reference, in order. -/
def placeLocs : List Pending → List Nat
  | .arg (.place r) :: ps => r.loc :: placeLocs ps
  | _ :: ps => placeLocs ps
  | [] => []

/-- The cells passed by reference by a list of evaluated arguments are
those of its first, then those of the rest. -/
theorem placeLocs_cons (p : Pending) (ps : List Pending) :
    placeLocs (p :: ps) = placeLocs [p] ++ placeLocs ps := by
  rcases p with (_ | _ | _) | _ | _ | _ | _ <;> rfl

/-- Evaluating a scalar argument for a scalar parameter, without reading
it, gives an operand or a value of the parameter's type, or the cell of
the variable passed `mut`, and overwrites only scalars in cells of the
variables. -/
theorem prepareArg_scalar {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (noStructs : prog.structs = []) (param : scalarParam prm = true) (scalarA : scalarExpr a = true)
    (typed : ScalarTyped prog vars a prm.ty) (place : prm.conv = .mutable → ∃ x, a = .place (.var x))
    (runs : ScalarRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame m.store vars env) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [p] = (mutNames [a] [prm]).map (cellOf env)) := by
  have run := runs n m calls frame
  have scalarTy := (scalarParam_parts param).2
  have viaResult : Executes (evalResult prog n env a) m
      (fun r store => Returns prm.ty r ∧ Overwrites env m.store store) := run.result
  rcases (scalarParam_parts param).1 with conv | conv | conv
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    have names : mutNames [a] [prm] = [] := by simp [mutNames, conv]
    rw [names]
    unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [byValue, ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, rfl⟩
    all_goals first
      | (simp [scalarExpr] at scalarA; done)
      | (simp only [lateCall_nil noStructs]
         refine viaResult.bind ?_
         rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
         simp only [byValue, ite_true]
         exact Executes.pure ⟨hv.scalar scalarTy, grown, rfl⟩)
  · have names : mutNames [a] [prm] = [] := by simp [mutNames, conv]
    rw [names]
    unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, rfl⟩
    all_goals first
      | (simp [scalarExpr] at scalarA; done)
      | (simp only [lateCall_nil noStructs, Option.isSome_none, Bool.false_eq_true, ite_false]
         cases n with
         | zero => exact Executes.bind (Executes.out m (fun _ _ => False)) fun _ _ h => h.elim
         | succ k =>
           refine ((runs k m (calls.mono (Nat.le_succ k)) frame).result).bind ?_
           rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
           exact Executes.pure ⟨OperandAt.val hv, grown, rfl⟩)
  · obtain ⟨x, rfl⟩ := place conv
    have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    generalize hty : prm.ty = t at typed
    cases typed with
    | var found scalar init =>
      have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found)
      rw [name] at lookup
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, varBinding]
      unfold prepareArg
      rw [conv]
      simp only [byValue]
      have read : ReadOnly (do pure (Pending.arg (.place (← placeRef prog n env (.var x))))) m
          (Pending.arg (.place ⟨loc, []⟩)) :=
        (readVariableRef lookup prog n m).bind (ReadOnly.pure _ m)
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨⟨conv, rfl, ⟨_, lookup_mem lookup, rfl⟩, w, slot, hty ▸ cell.full (init trivial)⟩,
        Overwrites.refl _ _, ?_⟩
      simp [placeLocs, mutNames, conv, cell']

/-- The arguments `args` of a call of `fd`: one for each parameter, each a
scalar expression of its parameter's type that runs at it; the argument
of a `mut` parameter is a variable, and no variable is passed to two
`mut` parameters. -/
structure ArgsRun (prog : Program) (vars : List VarState) (env : Env) (fd : FunDecl)
    (args : List Expr) : Prop where
  arity : args.length = fd.params.length
  scalar : ∀ a ∈ args, scalarExpr a = true
  typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ScalarTyped prog vars a prm.ty
  runs : ∀ a prm, (a, prm) ∈ args.zip fd.params → ScalarRuns prog vars env a prm.ty
  places : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x)
  exclusive : (mutNames args fd.params).Nodup

/-- Evaluating the scalar arguments of a call to a function with scalar
parameters, without reading them, gives for each parameter an argument
of it, after the ones evaluated before, passes by reference the cells of
the variables passed `mut`, in order, and overwrites only scalars in
cells of the variables. -/
theorem evalArgs_scalar {prog : Program} {vars : List VarState} {env : Env}
    (noStructs : prog.structs = []) :
    ∀ (params : List Param) (args : List Expr) (acc : List Pending) (fuel : Nat) (m : Machine),
      (∀ prm ∈ params, scalarParam prm = true) → args.length = params.length →
      (∀ a ∈ args, scalarExpr a = true) →
      (∀ a prm, (a, prm) ∈ args.zip params → ScalarTyped prog vars a prm.ty) →
      (∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∃ x, a = .place (.var x)) →
      (∀ a prm, (a, prm) ∈ args.zip params → ScalarRuns prog vars env a prm.ty) →
      SafeCalls prog fuel → ScalarFrame m.store vars env →
      Executes (evalArgs prog fuel env params args acc) m (fun ps store => ∃ new,
        ps = acc.reverse ++ new ∧ new.length = params.length ∧
        (∀ prm p, (prm, p) ∈ params.zip new → PendingAt env store prm p) ∧
        placeLocs new = (mutNames args params).map (cellOf env) ∧ Overwrites env m.store store)
  | _, _, _, 0, _, _, _, _, _, _, _, _, _ => Executes.out _ _
  | [], [], acc, n + 1, m, _, _, _, _, _, _, _, _ =>
    (Executes.pure ⟨[], by simp, rfl, by simp, rfl, Overwrites.refl _ _⟩).nested 1
  | [], _ :: _, _, _ + 1, _, _, length, _, _, _, _, _, _
  | _ :: _, [], _, _ + 1, _, _, length, _, _, _, _, _, _ => by
    simp at length
  | prm :: tail, a :: rest, acc, n + 1, m, scalar, length, scalarArgs, typed, places, runs, calls,
      frame => by
    rw [evalArgs]
    have here := prepareArg_scalar noStructs (scalar prm (.head _)) (scalarArgs a (.head _))
      (typed a prm (by simp)) (places a prm (by simp)) (runs a prm (by simp)) n m
      (calls.mono (Nat.le_succ n)) frame
    apply (here.nested 1).bind
    rintro p s ⟨pending, grown, locs⟩
    apply (evalArgs_scalar noStructs tail rest (p :: acc) n s (fun q mem => scalar q (.tail _ mem))
      (by simpa using length) (fun b mem => scalarArgs b (.tail _ mem))
      (fun b q mem => typed b q (by simp [mem])) (fun b q mem => places b q (by simp [mem]))
      (fun b q mem => runs b q (by simp [mem])) (calls.mono (Nat.le_succ n))
      (frame.overwrite grown)).weaken
    rintro ps store ⟨new, rfl, len, pendingRest, locsRest, later⟩
    refine ⟨p :: new, by simp, by simp [len], fun q b mem => ?_, ?_, grown.trans later⟩
    · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | mem
      · exact pending.overwrite later
      · exact pendingRest q b mem
    · rw [placeLocs_cons, locs, locsRest]
      have split : mutNames (a :: rest) (prm :: tail) = mutNames [a] [prm] ++ mutNames rest tail := by
        simp [mutNames]
      rw [split, List.map_append]

end MojoGrimoire.Soundness
