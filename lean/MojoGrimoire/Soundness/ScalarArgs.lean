import MojoGrimoire.Soundness.ScalarFrame
import MojoGrimoire.Soundness.Runs

/-!
The arguments of a call to a function with scalar parameters. Each
argument is evaluated in order: one passed `var` is copied, its place
located or its value computed, one passed `read` is a place located or a
value computed, and one passed `mut`, a variable, is located: the callee
gets the caller's own cell. A variable passed by value is located, not
read (`prepareVar`); once every argument is evaluated, each is read into a
value, from the store the last one leaves
(`MojoGrimoire.Soundness.ScalarOrder`). A later argument may call a
function that overwrites the cell of a variable located before it, with a
scalar of the same type.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An argument for the parameter `prm` as the call receives it: a value
of the parameter's type, or, for a `mut` parameter, the root of the cell
of a variable of `env` that holds a scalar of the type. -/
def ArgAt (env : Env) (store : Array Value) (prm : Param) : Arg → Prop
  | .value v => ScalarValue prm.ty v
  | .place r => prm.conv = .mutable ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref.loc = r.loc) ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w
  | .temp _ => False

/-- An argument keeps its type in a store that overwrites its own. -/
theorem ArgAt.overwrite {env outer store store' prm a} (h : ArgAt env store prm a)
    (ext : Overwrites outer store store') : ArgAt env store' prm a := by
  match a, h with
  | .value _, h => exact h
  | .place _, ⟨conv, path, named, w, slot, typed⟩ =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact ⟨conv, path, named, w', slot', typed'⟩

/-- An argument for the parameter `prm`, evaluated but not yet read: an
operand of the parameter's type, copied into a `var` parameter or read for
a `read` one, or an argument of the parameter as the call receives it. -/
def PendingAt (env : Env) (store : Array Value) (prm : Param) : Pending → Prop
  | .copy o | .load o => OperandAt store prm.ty o
  | .arg a => ArgAt env store prm a
  | _ => False

/-- An evaluated argument keeps its type in a store that overwrites its own. -/
theorem PendingAt.overwrite {env outer store store' prm p} (h : PendingAt env store prm p)
    (ext : Overwrites outer store store') : PendingAt env store' prm p := by
  match p, h with
  | .copy _, h | .load _, h => exact OperandAt.overwrite h ext
  | .arg _, h => exact ArgAt.overwrite h ext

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

/-- An operand of a scalar type is read, read-only, as the value it holds. -/
theorem OperandAt.loadExact {m : Machine} {t o} (h : OperandAt m.store t o)
    (prog : Program) (fuel : Nat) (env : Env) :
    ReadOnly (loadOperand prog fuel env o) m (operandValue m.store o) := by
  cases h with
  | val typed =>
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (ReadOnly.pure _ m).nested 1
  | loc slot typed =>
    simp only [operandValue, slot, Option.getD_some]
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (readRoot slot typed).nested 1

/-- The value of an operand of a scalar type has the type. -/
theorem OperandAt.value {store : Array Value} {t : Ty} {o : Operand} (h : OperandAt store t o)
    (scalar : t = .int ∨ t = .bool) : ScalarValue t (operandValue store o) := by
  cases h with
  | val typed => exact typed.scalar scalar
  | loc slot typed => simpa only [operandValue, slot, Option.getD_some] using typed

/-- Evaluated scalar arguments, read from a store, give an argument of
each parameter, in the store. -/
theorem pendingValues_args {env : Env} {store : Array Value} {params : List Param} {ps : List Pending}
    (scalar : ∀ prm ∈ params, scalarParam prm = true)
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt env store prm p) :
    ∀ prm a, (prm, a) ∈ params.zip (ps.map (pendingValue store)) → ArgAt env store prm a := by
  intro prm a mem
  rw [List.zip_map_right, List.mem_map] at mem
  obtain ⟨⟨q, p⟩, hp, eq⟩ := mem
  simp only [Prod.map, id, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  match p, pending q p hp with
  | .arg _, h => exact h
  | .copy o, h | .load o, h => exact h.value (scalarParam_parts (scalar q (List.of_mem_zip hp).1)).2

/-- A variable as an operand is located, not read: the operand is its
cell, and the machine is unchanged. -/
theorem operandVar {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b)
    (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (evalOperand prog fuel env (.place (.var x))) m (.loc b.ref) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n => exact ((readVariableRef lookup prog n m).bind (ReadOnly.pure (Operand.loc b.ref) m)).nested 1

/-- A call that runs no code of a struct is no subscript read late. -/
theorem lateCall_free {prog : Program} {f : Name} (free : structFree prog f = true) (args : List Expr) :
    Interp.lateCall prog (.call f args) = none := by
  simp [Interp.lateCall, lateGetter_free free]

/-- A call that runs no code of a struct is no test that copies its operand
into a `var self`. -/
theorem copiedTest_free {prog : Program} {f : Name} (free : structFree prog f = true) (args : List Expr) :
    copiedTest prog (.call f args) = none := by
  unfold copiedTest boolTest
  split
  · rename_i g x heq
    injection heq with hf
    subst hf
    split
    · rename_i s h
      simp [methodStruct_free free h]
    · rfl
  · rfl

/-- No typed scalar operand is a subscript read late: its calls run no
code of a struct. -/
theorem lateCall_typed {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) : Interp.lateCall prog a = none := by
  cases typed with
  | call callee => exact lateCall_free callee.free _
  | len free | lenList free => exact lateCall_free free _
  | _ => rfl

/-- No typed scalar operand is a test that copies it into a `var self`:
its calls run no code of a struct. -/
theorem copiedTest_typed {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars e t) : copiedTest prog e = none := by
  cases typed with
  | call callee => exact copiedTest_free callee.free _
  | len free | lenList free => exact copiedTest_free free _
  | _ => rfl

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

/-- A variable passed to a scalar parameter is located, not read: it is
passed as a copy of its cell to a `var` parameter, as a load of its cell
to a `read` one, and as its cell to a `mut` one, and the machine is
unchanged. Its value is read once every argument is evaluated. -/
theorem prepareVar {prog : Program} {env : Env} {x : Name} {b : Binding} {prm : Param} {n : Nat}
    {m : Machine} {copyResult : Expr → EvalM Result} (lookup : env.lookup x = some b)
    (param : scalarParam prm = true) :
    ReadOnly (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      copyResult prm (.place (.var x))) m
      (match prm.conv with
        | .owned => .copy (.loc b.ref)
        | .mutable => .arg (.place b.ref)
        | _ => .load (.loc b.ref)) := by
  have operand := operandVar lookup prog n m
  rcases (scalarParam_parts param).1 with conv | conv | conv
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    unfold prepareArg
    rw [conv]
    simp only [byValue, ite_true]
    exact operand.bind (ReadOnly.pure _ m)
  · unfold prepareArg
    rw [conv]
    simp only [ite_true]
    exact operand.bind (ReadOnly.pure _ m)
  · have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    unfold prepareArg
    rw [conv]
    simp only [byValue]
    exact (readVariableRef lookup prog n m).bind (ReadOnly.pure _ m)

/-- Evaluating a scalar argument for a scalar parameter, without reading
it, gives an operand or a value of the parameter's type, or the cell of
the variable passed `mut`, and overwrites only scalars in cells of the
variables. -/
theorem prepareArg_scalar {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : scalarParam prm = true) (scalarA : scalarExpr a = true)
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
      | (simp only [lateCall_typed typed]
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
      | (simp only [lateCall_typed typed, Option.isSome_none, Bool.false_eq_true, ite_false]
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
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv, varBinding] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨⟨conv, rfl, ⟨_, lookup_mem lookup, rfl⟩, w, slot, hty ▸ (cell.full (init trivial)).toScalar scalar⟩,
        Overwrites.refl _ _, ?_⟩
      simp [placeLocs, mutNames, conv, cell']

/-- The order of a call's arguments: the first is evaluated, without
being read, from the machine `m`, and the others, left to right, from the
machine it leaves. -/
theorem argsOrder {prog : Program} {env : Env} {prm : Param} {prms : List Param} {a : Expr}
    {rest : List Expr} {acc : List Pending} {n : Nat} {m : Machine} {P : Pending → Machine → Prop}
    {post : List Pending → Machine → Prop}
    (first : RunsAs (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m P)
    (later : ∀ p s, P p s → RunsAs (evalArgs prog n env prms rest (p :: acc)) s post) :
    RunsAs (evalArgs prog (n + 1) env (prm :: prms) (a :: rest) acc) m post := by
  rw [evalArgs]
  exact (first.nested 1).bind later

/-- Once every argument is evaluated, the evaluated arguments are given
in the order of the arguments, and nothing changes. -/
theorem argsDone {prog : Program} {env : Env} {acc : List Pending} {n : Nat} {m : Machine}
    {post : List Pending → Machine → Prop} (h : post acc.reverse m) :
    RunsAs (evalArgs prog (n + 1) env [] [] acc) m post :=
  (RunsAs.pure h).nested 1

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
theorem evalArgs_scalar {prog : Program} {vars : List VarState} {env : Env} :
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
    RunsAs.executes (argsDone ⟨[], by simp, rfl, by simp, rfl, Overwrites.refl _ _⟩)
  | [], _ :: _, _, _ + 1, _, _, length, _, _, _, _, _, _
  | _ :: _, [], _, _ + 1, _, _, length, _, _, _, _, _, _ => by
    simp at length
  | prm :: tail, a :: rest, acc, n + 1, m, scalar, length, scalarArgs, typed, places, runs, calls,
      frame => by
    have here := prepareArg_scalar (scalar prm (.head _)) (scalarArgs a (.head _))
      (typed a prm (by simp)) (places a prm (by simp)) (runs a prm (by simp)) n m
      (calls.mono (Nat.le_succ n)) frame
    refine RunsAs.executes (argsOrder here.runs fun p s ⟨pending, grown, locs⟩ => ?_)
    refine (evalArgs_scalar tail rest (p :: acc) n s (fun q mem => scalar q (.tail _ mem))
      (by simpa using length) (fun b mem => scalarArgs b (.tail _ mem))
      (fun b q mem => typed b q (by simp [mem])) (fun b q mem => places b q (by simp [mem]))
      (fun b q mem => runs b q (by simp [mem])) (calls.mono (Nat.le_succ n))
      (frame.overwrite grown)).runs.weaken ?_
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
