import MojoGrimoireProofs.Soundness.StructGrammar
import MojoGrimoireProofs.Soundness.StructConstruct
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
The arguments of a call of a function whose parameters are scalars or
`read` parameters of a struct type. Each argument is evaluated in order,
without being read. A scalar argument is evaluated as for a function with
scalar parameters. A struct argument forwards a read-only borrow at
its field path or constructs a value in a fresh temporary. The temporaries of a
call lie past every cell that the caller had, in distinct cells, and a
later argument, which may overwrite only scalars in the caller's cells,
leaves them as they are.

Separately, preparing a borrowed list argument borrows a whole cell.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A struct parameter is passed by reference. -/
theorem passedByValue_struct {prog : Program} {prm : Param} (h : structParam prog prm = true) :
    passedByValue prog prm = false ∧ prm.conv = .read := by
  simp only [structParam, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨conv, ty⟩ := h
  refine ⟨?_, conv⟩
  split at ty
  · rename_i s hs
    simp only [Option.any_eq_true] at ty
    obtain ⟨sd, found, reg⟩ := ty
    rw [Check.passedByValue_read prog conv, hs, Check.byValueIn_struct, Check.dataStruct_found found]
    simpa using reg
  · cases ty

/-- A parameter that an argument of the fragment is passed to: `read`,
`var` or `mut`, and passed by reference only when it is `mut` or a struct
parameter. Each parameter of a scalar function, each struct parameter, and
each field of a construction is one. -/
def ArgParam (prog : Program) (prm : Param) : Prop :=
  (prm.conv = .read ∨ prm.conv = .owned ∨ prm.conv = .mutable) ∧
    (passedByValue prog prm = false → prm.conv = .mutable ∨ structParam prog prm = true)

theorem ArgParam.scalar {prog : Program} {prm : Param} (h : scalarParam prm = true) : ArgParam prog prm := by
  refine ⟨(scalarParam_parts h).1, fun byRef => .inl ?_⟩
  rw [passedByValue_scalar h] at byRef
  simpa using byRef

theorem ArgParam.struct {prog : Program} {prm : Param} (h : structParam prog prm = true) : ArgParam prog prm :=
  ⟨.inl (passedByValue_struct h).2, fun _ => .inr h⟩

theorem ArgParam.owned {prog : Program} {prm : Param} (h : prm.conv = .owned) : ArgParam prog prm :=
  ⟨.inr (.inl h), fun byRef => by simp [Check.passedByValue_owned prog h] at byRef⟩

end MojoGrimoire.Soundness
