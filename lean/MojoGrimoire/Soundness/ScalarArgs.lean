import MojoGrimoire.Soundness.RefRoot
import MojoGrimoire.Soundness.Runs
import MojoGrimoire.Check.Methods

/-!
A call evaluates arguments from left to right. A scalar variable passed
by value is located during evaluation and read from the store the last
argument leaves. A later argument can change its value to another scalar
of the same type. A mutable argument names the cell of a variable,
directly or through a reference. A read-only struct argument can borrow
a place in a struct cell. A later write preserves its type.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An argument for the parameter `prm` as the call receives it: a value
of the parameter's type; for a `mut` parameter, the root of the cell of a
variable of `env` that holds a scalar of the type; a borrowed part of
a struct cell at or below a binding of the caller; or a temporary
struct passed read-only. When `parts`
is enabled a mutable borrow can name a whole struct or scalar field. A read-only list uses the
root of a caller's cell with the parameter's declared type. -/
def ArgAt (prog : Program) (env : Env) (store : Array Value) (prm : Param) (a : Arg)
    (parts : Bool := false) : Prop :=
  match a with
  | .value v => ScalarValue prm.ty v
  | .place r =>
    (prm.conv = .mutable ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref.loc = r.loc) ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w) ∨
    (StructBorrow parts prm ∧ (∃ b ∈ env, b.2.ref.loc = r.loc ∧ b.2.ref.path <+: r.path) ∧
      StructRoot store r ∧ ∃ w, partAt store r = some w ∧ WholeValue prog prm.ty w) ∨
    (prm.conv = .read ∧ r.path = [] ∧ (∃ b ∈ env, b.2.ref = r ∧ b.2.ty = prm.ty) ∧
      ∃ u, prm.ty = .list u ∧ ∃ es, store[r.loc]? = some (.list es) ∧ LocalValue prm.ty (.list es))
  | .temp r => prm.conv = .read ∧ r.path = [] ∧ (∃ S, prm.ty = .struct S) ∧
      ∃ w, store[r.loc]? = some w ∧ WholeValue prog prm.ty w
  | .tempBack _ r => prm.conv = .mutable ∧ r.path = [] ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w

/-- An argument keeps its type in a store that overwrites its own. -/
theorem ArgAt.overwrite {parts fields prog env outer store store' prm a} (h : ArgAt prog env store prm a parts)
    (ext : OverwritesAt fields outer store store')
    (valid : fields = [] ∨ checkProgram prog = .ok () := by left; rfl) : ArgAt prog env store' prm a parts := by
  match a, h with
  | .value _, h => exact h
  | .place _, .inl ⟨conv, path, named, w, slot, typed⟩ =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact .inl ⟨conv, path, named, w', slot', typed'⟩
  | .place _, .inr (.inl ⟨kind, named, root, _, part, whole⟩) =>
    exact .inr (.inl ⟨kind, named, ext.root root, ext.whole part whole (fun _ _ => valid)⟩)
  | .place _, .inr (.inr ⟨conv, path, named, u, ty, es, slot, typed⟩) =>
    exact .inr (.inr ⟨conv, path, named, u, ty, es, ext.list slot, typed⟩)
  | .temp r, ⟨conv, path, ty, w, slot, whole⟩ =>
    have held : partAt store ⟨r.loc, []⟩ = some w := by rw [partAt_root]; exact slot
    exact ⟨conv, path, ty, by simpa only [partAt_root] using ext.whole held whole (fun _ _ => valid)⟩
  | .tempBack _ _, ⟨conv, path, w, slot, typed⟩ =>
    obtain ⟨w', slot', typed'⟩ := ext.scalar slot typed
    exact ⟨conv, path, w', slot', typed'⟩

/-- An argument for the parameter `prm`, evaluated but not yet read: an
operand of the parameter's type, copied into a `var` parameter or read for
a `read` one, or an argument of the parameter as the call receives it. -/
def PendingAt (prog : Program) (env : Env) (store : Array Value) (prm : Param) (p : Pending)
    (parts : Bool := false) : Prop :=
  match p with
  | .copy o | .load o => OperandAt store prm.ty o
  | .arg a => ArgAt prog env store prm a parts
  | _ => False

/-- An evaluated argument keeps its type in a store that overwrites its own. -/
theorem PendingAt.overwrite {parts fields prog env outer store store' prm p} (h : PendingAt prog env store prm p parts)
    (ext : OverwritesAt fields outer store store')
    (valid : fields = [] ∨ checkProgram prog = .ok () := by left; rfl) : PendingAt prog env store' prm p parts := by
  match p, h with
  | .copy _, h | .load _, h => exact OperandAt.overwrite h ext
  | .arg _, h => exact ArgAt.overwrite h ext valid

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

/-- Loading the pending arguments cannot introduce a temporary to
copy back if none was prepared. -/
theorem pendingValues_noBack {ps : List Pending} (store : Array Value)
    (none : ∀ p ∈ ps, ∀ b r, p ≠ .arg (.tempBack b r)) :
    ∀ x ∈ ps.map (pendingValue store), ∀ b r, x ≠ .tempBack b r := by
  intro x mem b r
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  cases p with
  | arg a => exact fun h => none _ hp b r (congrArg Pending.arg h)
  | _ => intro h; cases h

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
theorem pendingValues_args {parts} {prog : Program} {env : Env} {store : Array Value} {params : List Param} {ps : List Pending}
    (each : ∀ prm ∈ params, scalarParam prm = true ∨ (∃ S, prm.ty = .struct S))
    (pending : ∀ prm p, (prm, p) ∈ params.zip ps → PendingAt prog env store prm p parts) :
    ∀ prm a, (prm, a) ∈ params.zip (ps.map (pendingValue store)) → ArgAt prog env store prm a parts := by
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
theorem lateCall_typed {policy} {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedIn policy prog strict vars a t) : Interp.lateCall prog a = none := by
  cases typed with
  | call callee => exact lateCall_free callee.free _
  | len free | lenList free => exact lateCall_free free _
  | construct _ cons | initializer _ cons => simp [Interp.lateCall, Check.lateGetter_of_none prog (calleeMethod_constructs cons)]
  | print free => exact lateCall_free free _
  | _ => rfl

/-- No typed scalar operand is a test that copies it into a `var self`:
its calls run no code of a struct, or construct one. -/
theorem copiedTest_typed {policy} {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ScalarTypedIn policy prog strict vars e t) : copiedTest prog e = none := by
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

/-- The derivation and evaluation of each expression argument.
Initializer arguments use root passing even when the expressions in
them contain ordinary calls with field arguments. -/
structure ArgsRunAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env) (fd : FunDecl)
    (args : List Expr) (policy : CallPolicy := .roots) (passing : CallPolicy := policy) : Prop where
  arity : args.length = fd.params.length
  typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ passing.borrow prog vars a prm →
    ScalarTypedIn policy prog True vars a prm.ty
  runs : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ passing.borrow prog vars a prm →
    TypedRunsAt prog ctx vars env a prm.ty
  checked : passing.checked prog vars args fd.params

abbrev ArgsRun (prog : Program) (vars : List VarState) (env : Env) (fd : FunDecl) (args : List Expr) :=
  ArgsRunAt prog (.scalar prog) vars env fd args .roots .roots

end MojoGrimoire.Soundness
