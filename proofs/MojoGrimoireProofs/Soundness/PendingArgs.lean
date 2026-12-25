import MojoGrimoireProofs.Soundness.RefRoot
import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoire.Check.Methods

/-!
Arguments that have been evaluated and wait for the call: what each one
gives, that a write to the caller's scalars leaves it as it is, and that
none of a scalar call is evaluated late. `Soundness/ScalarArgs.lean`
evaluates them in order.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An argument for the parameter `prm` as the call receives it: a scalar
of the parameter's type, or a struct that passes in registers to a `read`
one; for a `mut` parameter, the root of the cell of a
variable of `env` that holds a scalar of the type; a borrowed part of
a struct cell at or below a binding of the caller; or a temporary
struct passed read-only. When `parts`
is enabled a mutable borrow can name a whole struct or scalar field. A read-only list uses the
root of a caller's cell with the parameter's declared type. -/
def ArgAt (prog : Program) (env : Env) (store : Array Value) (prm : Param) (a : Arg)
    (parts : Bool := false) : Prop :=
  match a with
  | .value v => ScalarValue prm.ty v ∨ prm.conv = .read ∧ (∃ S, prm.ty = .struct S) ∧ WholeValue prog prm.ty v
  | .place r =>
    (prm.conv = .mutable ∧ r.path = [] ∧ (∃ b ∈ named env, b.2.ref.loc = r.loc) ∧
      ∃ w, store[r.loc]? = some w ∧ ScalarValue prm.ty w) ∨
    (StructBorrow parts prm ∧ (∃ b ∈ named env, b.2.ref.loc = r.loc ∧ b.2.ref.path <+: r.path) ∧
      StructRoot store r ∧ ∃ w, partAt store r = some w ∧ WholeValue prog prm.ty w) ∨
    (prm.conv = .read ∧ r.path = [] ∧ (∃ b ∈ named env, b.2.ref = r ∧ b.2.ty = prm.ty) ∧
      ∃ u, prm.ty = .list u ∧ ∃ es cap, store[r.loc]? = some (.list es cap) ∧ LocalValue prm.ty (.list es cap))
  | .temp r => prm.conv = .read ∧ r.path = [] ∧ (∃ S, prm.ty = .struct S) ∧
      ∃ w, store[r.loc]? = some w ∧ WholeValue prog prm.ty w
  | .tempWith .. => False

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
  | .place _, .inr (.inr ⟨conv, path, named, u, ty, es, cap, slot, typed⟩) =>
    exact .inr (.inr ⟨conv, path, named, u, ty, es, cap, ext.list slot, typed⟩)
  | .temp r, ⟨conv, path, ty, w, slot, whole⟩ =>
    have held : partAt store ⟨r.loc, []⟩ = some w := by rw [partAt_root]; exact slot
    exact ⟨conv, path, ty, by simpa only [partAt_root] using ext.whole held whole (fun _ _ => valid)⟩

/-- An argument for the parameter `prm`, evaluated but not yet read: an
operand of the parameter's type, copied into a `var` parameter or read for
a `read` one, or an argument of the parameter as the call receives it. -/
def PendingAt (prog : Program) (env : Env) (store : Array Value) (prm : Param) : Pending → Prop
  | .copy o | .load o => OperandAt store prm.ty o
  | .arg a => ArgAt prog env store prm a
  | _ => False

/-- An evaluated argument keeps its type in a store that overwrites its own. -/
theorem PendingAt.overwrite {fields prog env outer store store' prm p} (h : PendingAt prog env store prm p)
    (ext : OverwritesAt fields outer store store')
    (valid : fields = [] ∨ checkProgram prog = .ok () := by left; rfl) : PendingAt prog env store' prm p := by
  match p, h with
  | .copy _, h | .load _, h => exact OperandAt.overwrite h ext
  | .arg _, h => exact ArgAt.overwrite h ext valid

/-- The value that reading the operand `o` gives from `store`. -/
def operandValue (store : Array Value) : Operand → Value
  | .val v => v
  | .loc r => ((store[r.loc]?).bind (·.part r.path)).getD .none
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
    | succ n =>
      simp only [loadOperand, operandValue]
      exact (ReadOnly.pure _ m).nested 1
  | loc slot part typed =>
    simp only [operandValue, slot, part, Option.bind_some, Option.getD_some]
    cases fuel with
    | zero => exact ReadOnly.out _ _
    | succ n =>
      simp only [loadOperand]
      exact ((readPart slot part typed).bind (copiedScalar typed prog n _ m)).nested 1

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
    · exact .inl (h.value (scalarParam_parts scalar).2)
    · simp only [PendingAt, hS] at h
      exact h.notStruct.elim

/-- A variable as an operand is located, not read: the operand is its
cell, and the machine is unchanged. -/
theorem operandVar {env : Env} {x : Name} {b : Binding} (lookup : env.lookup x = some b)
    (prog : Program) (fuel : Nat) (m : Machine) :
    ReadOnly (evalOperand prog fuel env (.place (.var x))) m (.loc b.ref) := by
  cases fuel with
  | zero => exact ReadOnly.out _ _
  | succ n =>
    rw [evalOperand_place]
    exact ((variableResult lookup prog n m).bind (ReadOnly.pure (Operand.loc b.ref) m)).nested 1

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

/-- No typed operand is read late or moves its place: it is as the program
writes it. -/
theorem lateOperand_typed {prog : Program} {strict : Prop} {vars : List VarState} {a : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict vars a t) (env : Env) :
    a.asTransfer = a ∧ Interp.lateElem prog env a = none ∧ lateTemp prog env a = none ∧
      lateOperand prog env a = false := by
  have late := lateCall_typed typed
  cases typed <;> exact ⟨rfl, rfl, rfl, by simp [lateOperand, Expr.dyingAfter?, Expr.movedApart?, late, Interp.lateElem]⟩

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

end MojoGrimoire.Soundness
