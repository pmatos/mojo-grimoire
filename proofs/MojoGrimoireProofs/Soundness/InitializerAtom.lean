import MojoGrimoireProofs.Soundness.InitializerFrame

/-!
Scalar expressions for an initializer assignment and the arguments of
a fieldwise construction. A scalar parameter can be located and read
without consulting the partially initialized receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- An integer, a Boolean or a scalar parameter of the initializer. -/
inductive InitializerAtom (ps : List Param) : Expr → Ty → Prop where
  | int (k : Int) : InitializerAtom ps (.int k) .int
  | bool (b : Bool) : InitializerAtom ps (.bool b) .bool
  | param {p : Param} (mem : p ∈ ps) (sc : scalarParam p = true) :
      InitializerAtom ps (.place (.var p.name)) p.ty

variable {ps : List Param} {e : Expr} {t : Ty} {prog : Program} {m : Machine} {rest : Env}

/-- Evaluating the expression as a value preserves the machine and
gives a whole value of the indicated type. -/
theorem InitializerAtom.value (atom : InitializerAtom ps e t) (cells : ParamCells prog ps m.store rest)
    (unique : ("self" :: ps.map Param.name).Nodup) (name : Name) (loc n : Nat) :
    Gives (evalExpr prog n (receiverEnv name loc rest) e) m (WholeValue prog t) := by
  cases atom with
  | int k => exact ⟨_, .scalar (.intLit k), fun _ => readInt ..⟩
  | bool b => exact ⟨_, .scalar (.bool b), fun _ => readBool ..⟩
  | param mem sc =>
    obtain ⟨b, w, bound, part, scalar⟩ := cells.receiverParam unique mem sc name loc
    refine ⟨w, .scalar scalar, ?_⟩
    obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k => exact ((readVariableRef bound prog k m).bind (readPart slot inner scalar)).nested 1

/-- A parameter operand names its cell until loading. Both steps are
read-only and the value loaded is whole at the indicated type. -/
theorem InitializerAtom.operand (atom : InitializerAtom ps e t) (cells : ParamCells prog ps m.store rest)
    (unique : ("self" :: ps.map Param.name).Nodup) (name : Name) (loc n : Nat) :
    ∃ o v, ReadOnly (evalOperand prog n (receiverEnv name loc rest) e) m o ∧
      ReadOnly (loadOperand prog n (receiverEnv name loc rest) o) m v ∧ WholeValue prog t v := by
  obtain ⟨v, whole, read⟩ := atom.value cells unique name loc (n - 2)
  cases atom with
  | param mem sc =>
    obtain ⟨b, w, bound, part, scalar⟩ := cells.receiverParam unique mem sc name loc
    refine ⟨_, w, operandVar bound prog n m, ?_, .scalar scalar⟩
    obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k => exact (readPart slot inner scalar).nested 1
  | int _ | bool _ =>
    refine ⟨.val v, v, ?_, ?_, whole⟩
    · cases n with
      | zero => exact ReadOnly.out _ _
      | succ k =>
        apply ReadOnly.nested
        refine ReadOnly.bind (a := Result.value v) ?_ (ReadOnly.pure _ _)
        cases k with
        | zero => exact ReadOnly.out _ _
        | succ _ => exact (read.bind (ReadOnly.pure (Result.value v) m)).nested 1
    · cases n with
      | zero => exact ReadOnly.out _ _
      | succ _ => exact (ReadOnly.pure _ _).nested 1

end MojoGrimoire.Soundness
