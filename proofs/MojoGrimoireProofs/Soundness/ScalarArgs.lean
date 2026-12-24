import MojoGrimoireProofs.Soundness.RefRoot
import MojoGrimoireProofs.Soundness.Runs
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
structure ArgsRunAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env) (fd : FunDecl)
    (args : List Expr) : Prop where
  arity : args.length = fd.params.length
  typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog vars a prm → ScalarTyped prog vars a prm.ty
  runs : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog vars a prm → TypedRunsAt prog ctx vars env a prm.ty
  places : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x)
  exclusive : ((mutNames args fd.params).map (varRoot vars)).Nodup
  changeable : MutChangeable vars args fd.params

abbrev ArgsRun (prog : Program) := ArgsRunAt prog (.scalar prog)

end MojoGrimoire.Soundness
