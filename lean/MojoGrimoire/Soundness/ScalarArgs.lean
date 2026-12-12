import MojoGrimoire.Soundness.RefRoot
import MojoGrimoire.Soundness.Runs
import MojoGrimoire.Check.Methods

/-!
A call evaluates arguments from left to right. A scalar variable passed
by value is located during evaluation and read from the store the last
argument leaves. A later argument can change its value to another scalar
of the same type. A mutable argument names the cell of a variable,
directly or through a reference. A read-only struct argument can borrow
a place in a struct cell, which scalar overwrites preserve.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An argument for the parameter `prm` as the call receives it: a value
of the parameter's type; for a `mut` parameter, the root of the cell of a
variable of `env` that holds a scalar of the type; or, for a `read`
parameter of a struct type, a place in a struct cell or the root of a
temporary holding a whole value of the type. A read-only list uses the
root of a caller's cell with the parameter's declared type. -/
def ArgAt (prog : Program) (env : Env) (store : Array Value) (prm : Param) : Arg → Prop
  | .value v => ScalarValue prm.ty v
  | .place r =>
    (prm.conv = .mutable ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref.loc = r.loc) ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w) ∨
    (prm.conv = .read ∧ (∃ S, prm.ty = .struct S) ∧ (∃ b ∈ env, b.2.ref.loc = r.loc) ∧
      StructRoot store r ∧ ∃ w, partAt store r = some w ∧ WholeValue prog prm.ty w) ∨
    (prm.conv = .read ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref = r ∧ b.2.ty = prm.ty) ∧
      ∃ u, prm.ty = .list u ∧ ∃ es, store[r.loc]? = some (.list es) ∧ LocalValue prm.ty (.list es))
  | .temp r => prm.conv = .read ∧ r.path = [] ∧ (∃ S, prm.ty = .struct S) ∧
      ∃ w, store[r.loc]? = some w ∧ WholeValue prog prm.ty w
  | .tempBack _ r => prm.conv = .mutable ∧ r.path = [] ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w

/-- A cell of a store that holds a whole value of a struct type keeps it
in a store that overwrites the first: only scalars are overwritten. -/
theorem Overwrites.struct {prog : Program} {env : Env} {old new : Array Value} (h : Overwrites env old new)
    {i : Nat} {S : Name} {w : Value} (slot : old[i]? = some w) (whole : WholeValue prog (.struct S) w) :
    new[i]? = some w := by
  obtain ⟨s, fs, rfl⟩ := whole.structShape
  exact (h.keepsStruct (getElem?_eq_some_iff.mp slot).choose slot).trans slot

/-- An argument keeps its type in a store that overwrites its own. -/
theorem ArgAt.overwrite {prog env outer store store' prm a} (h : ArgAt prog env store prm a)
    (ext : Overwrites outer store store') : ArgAt prog env store' prm a := by
  match a, h with
  | .value _, h => exact h
  | .place _, .inl ⟨conv, path, named, w, slot, typed⟩ =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact .inl ⟨conv, path, named, w', slot', typed'⟩
  | .place r, .inr (.inl ⟨conv, ty, named, ⟨s, fs, slot⟩, w, part, whole⟩) =>
    have kept := ext.keepsStruct (getElem?_eq_some_iff.mp slot).choose slot
    exact .inr (.inl ⟨conv, ty, named, ⟨s, fs, kept.trans slot⟩, w, by simpa only [partAt, kept] using part, whole⟩)
  | .place _, .inr (.inr ⟨conv, path, named, u, ty, es, slot, typed⟩) =>
    exact .inr (.inr ⟨conv, path, named, u, ty, es, ext.list slot, typed⟩)
  | .temp _, ⟨conv, path, ⟨S, ty⟩, w, slot, whole⟩ =>
    exact ⟨conv, path, ⟨S, ty⟩, w, ext.struct slot (ty ▸ whole), whole⟩
  | .tempBack _ _, ⟨conv, path, w, slot, typed⟩ =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact ⟨conv, path, w', slot', typed'⟩

/-- An argument for the parameter `prm`, evaluated but not yet read: an
operand of the parameter's type, copied into a `var` parameter or read for
a `read` one, or an argument of the parameter as the call receives it. -/
def PendingAt (prog : Program) (env : Env) (store : Array Value) (prm : Param) : Pending → Prop
  | .copy o | .load o => OperandAt store prm.ty o
  | .arg a => ArgAt prog env store prm a
  | _ => False

/-- An evaluated argument keeps its type in a store that overwrites its own. -/
theorem PendingAt.overwrite {prog env outer store store' prm p} (h : PendingAt prog env store prm p)
    (ext : Overwrites outer store store') : PendingAt prog env store' prm p := by
  match p, h with
  | .copy _, h | .load _, h => exact OperandAt.overwrite h ext
  | .arg _, h => exact ArgAt.overwrite h ext

/-- The value that reading the operand `o` gives from `store`. -/
def operandValue (store : Array Value) : Operand → Value
  | .val v => v
  | .loc r => ((store[r.loc]?).bind (·.get r.path)).getD .none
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
  | loc slot part typed =>
    simp only [operandValue, slot, part, Option.bind_some, Option.getD_some]
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n => exact (readPart slot part typed).nested 1

/-- The value of an operand of a scalar type has the type. -/
theorem OperandAt.value {store : Array Value} {t : Ty} {o : Operand} (h : OperandAt store t o)
    (scalar : t = .int ∨ t = .bool) : ScalarValue t (operandValue store o) := by
  cases h with
  | val typed => exact typed.scalar scalar
  | loc slot part typed => simpa only [operandValue, slot, part, Option.bind_some, Option.getD_some] using typed

/-- No operand has a struct type. -/
theorem OperandAt.notStruct {store : Array Value} {S : Name} {o : Operand}
    (h : OperandAt store (.struct S) o) : False := by
  cases h with
  | val typed => rcases typed with ⟨-, h⟩ | h <;> cases h
  | loc _ _ typed => cases typed

/-- Evaluated arguments, read from a store, give an argument of each
parameter, a scalar or a struct one, in the store. -/
theorem pendingValues_args {prog : Program} {env : Env} {store : Array Value} {params : List Param} {ps : List Pending}
    (each : ∀ prm ∈ params, scalarParam prm = true ∨ (∃ S, prm.ty = .struct S))
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt prog env store prm p) :
    ∀ prm a, (prm, a) ∈ params.zip (ps.map (pendingValue store)) → ArgAt prog env store prm a := by
  intro prm a mem
  rw [List.zip_map_right, List.mem_map] at mem
  obtain ⟨⟨q, p⟩, hp, eq⟩ := mem
  simp only [Prod.map, id, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  match p, pending q p hp with
  | .arg _, h => exact h
  | .copy o, h | .load o, h =>
    rcases each q (List.of_mem_zip hp).1 with scalar | ⟨S, hS⟩
    · exact h.value (scalarParam_parts scalar).2
    · simp only [PendingAt, hS] at h
      exact h.notStruct.elim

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

/-- No typed operand is a subscript read late: its calls run no code of a
struct, or construct one. -/
theorem lateCall_typed {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) : Interp.lateCall prog a = none := by
  cases typed with
  | call callee => exact lateCall_free callee.free _
  | len free | lenList free => exact lateCall_free free _
  | construct _ cons | initializer _ cons => simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)]
  | print free => exact lateCall_free free _
  | _ => rfl

/-- No typed scalar operand is a test that copies it into a `var self`:
its calls run no code of a struct, or construct one. -/
theorem copiedTest_typed {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars e t) : copiedTest prog e = none := by
  cases typed with
  | call callee => exact copiedTest_free callee.free _
  | len free | lenList free => exact copiedTest_free free _
  | construct _ cons | initializer _ cons =>
    have h := calleeMethod_constructs cons
    unfold copiedTest boolTest
    split
    · rename_i g x heq
      injection heq with hf
      subst hf
      simp [h]
    · rfl
  | print free => exact copiedTest_free free _
  | _ => rfl

/-- The cell that the environment `env` binds to the name `x`. -/
def cellOf (env : Env) (x : Name) : Nat := ((env.lookup x).map (·.ref.loc)).getD 0

/-- The places passed to mutable parameters, in order. A forwarded
`read` argument is also a place but may occur more than once. -/
def placeLocs : List Param → List Pending → List Nat
  | prm :: prms, .arg (.place r) :: ps =>
    if prm.conv == .mutable then r.loc :: placeLocs prms ps else placeLocs prms ps
  | _ :: prms, _ :: ps => placeLocs prms ps
  | _, _ => []

/-- The mutable places of a list are those of its first argument,
then those of the rest. -/
theorem placeLocs_cons (prm : Param) (prms : List Param) (p : Pending) (ps : List Pending) :
    placeLocs (prm :: prms) (p :: ps) = placeLocs [prm] [p] ++ placeLocs prms ps := by
  rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> first | rfl | simp [placeLocs]; split <;> rfl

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
    (param : scalarParam prm = true) (shape : exprShape a = true)
    (typed : ScalarTyped prog vars a prm.ty) (place : prm.conv = .mutable → ∃ x, a = .place (.var x))
    (runs : ScalarRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame prog m.store vars env building) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ b r, p ≠ .arg (.tempBack b r))) := by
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
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, rfl, by rintro b r ⟨⟩⟩
    all_goals first
      | (simp [exprShape] at shape; done)
      | (simp only [lateCall_typed typed]
         refine viaResult.bind ?_
         rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
         simp only [byValue, ite_true]
         exact Executes.pure ⟨hv.scalar scalarTy, grown, rfl, by rintro b r ⟨⟩⟩)
  · have names : mutNames [a] [prm] = [] := by simp [mutNames, conv]
    rw [names]
    unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, rfl, by rintro b r ⟨⟩⟩
    all_goals first
      | (simp [exprShape] at shape; done)
      | (simp only [lateCall_typed typed, Option.isSome_none, Bool.false_eq_true, ite_false]
         cases n with
         | zero => exact Executes.bind (Executes.out m (fun _ _ => False)) fun _ _ h => h.elim
         | succ k =>
           refine ((runs k m (calls.mono (Nat.le_succ k)) frame).result).bind ?_
           rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
           exact Executes.pure ⟨OperandAt.val hv, grown, rfl, by rintro b r ⟨⟩⟩)
  · obtain ⟨x, rfl⟩ := place conv
    have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    generalize hty : prm.ty = t at typed
    cases typed with
    | var found access scalar init =>
      have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found) access scalar
      rw [name] at lookup
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, varBinding]
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv, varBinding] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨.inl ⟨conv, rfl, ⟨_, lookup_mem lookup, rfl⟩, w, slot, hty ▸ (cell.full (init trivial)).toScalar scalar⟩,
        Overwrites.refl _ _, ?_, by rintro b r ⟨⟩⟩
      simp [placeLocs, mutNames, conv, cell']
    | refVar found access scalar init =>
      obtain ⟨b, w, loc, cell, lookup, -, at_, slot, root, value⟩ := frame.refCell found access scalar
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, at_]
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨.inl ⟨conv, by rw [at_], ⟨_, lookup_mem lookup, rfl⟩, cell, by rw [at_]; exact slot,
        hty ▸ value (init trivial w root)⟩, Overwrites.refl _ _, ?_, by rintro b r ⟨⟩⟩
      simp [placeLocs, mutNames, conv, cell', at_]
    | field _ _ _ notVar => exact absurd rfl (notVar x)

/-- The order of a call's arguments: the first is prepared, without being
read, from the machine `m`, then the temporary of an `Int`'s element is
made, if it is one, and the others, left to right, from the machine it
leaves. -/
theorem argsOrder {prog : Program} {env : Env} {prm : Param} {prms : List Param} {a : Expr}
    {rest : List Expr} {acc : List Pending} {n : Nat} {m : Machine} {P : Pending → Machine → Prop}
    {post : List Pending → Machine → Prop}
    (first : RunsAs (do
      let p ← prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
        (fun a => match (generalizing := false) n with
          | 0 => fail .outOfFuel
          | k + 1 => evalResult prog k env a) prm a
      intElemArg prog env prm a p) m P)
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

/-- The arguments `args` of a call of `fd`: one for each parameter, each an
expression of its parameter's type that runs at it, a scalar expression
or, for a struct parameter, a construction or a forwarded borrow.
The argument of a `mut`
parameter is a variable that may be changed, and no two of them reach the
same variable. -/
structure ArgsRun (prog : Program) (vars : List VarState) (env : Env) (fd : FunDecl)
    (args : List Expr) : Prop where
  arity : args.length = fd.params.length
  typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog vars a prm → ScalarTyped prog vars a prm.ty
  runs : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog vars a prm → TypedRuns prog vars env a prm.ty
  places : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x)
  exclusive : ((mutNames args fd.params).map (varRoot vars)).Nodup
  changeable : MutChangeable vars args fd.params

end MojoGrimoire.Soundness
