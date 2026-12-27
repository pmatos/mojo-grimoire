import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Check.TypePhase
import MojoGrimoireProofs.Check.EnvCases

/-!
Changing function bodies leaves the checker's declaration tables,
parameter and field types, and recursive field resolution intact.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

namespace DeclPreservation

theorem fieldTy_eq (p : Program) (sd : StructDecl) (f : Name) :
    fieldTy (elabStruct p sd) f = fieldTy sd f := rfl

/-- Field edges and their bounded reachability search are invariant,
including the result when the supplied search fuel runs out. -/
theorem successors_eq (p : Program) (edge : Ty → Bool) (x : Name) :
    successors (elabProgram p) edge x = successors p edge x := by
  simp only [successors, findStruct_eq]
  cases findStruct p x <;> rfl

/-- Elaboration keeps the name of a function, and so the check of it. -/
theorem checkFunctionName_eq (p : Program) (fd : FunDecl) :
    checkFunctionName (elabFun p fd) = checkFunctionName fd := rfl

/-- A struct keeps its fields and copying under elaboration, so the clash of
a field named `copy` agrees. -/
theorem checkCopyField_eq (p : Program) (sd : StructDecl) :
    checkCopyField (elabStruct p sd) = checkCopyField sd := rfl

/-- A struct keeps its fields and the names of its methods under
elaboration, so the checks of their names agree. -/
theorem checkFieldNames_eq (p : Program) (sd : StructDecl) :
    checkFieldNames (elabStruct p sd) = checkFieldNames sd := by
  have inits : (elabStruct p sd).init.isSome = sd.init.isSome := Option.isSome_map
  have deinits : (elabStruct p sd).deinitDecls = sd.deinitDecls := rfl
  simp only [checkFieldNames, inits, deinits, fieldTy_eq]
  simp only [elabStruct, List.forIn_map]
  rfl

/-- Complete metadata and its default fallback both retain every declaration
in the same order, including a hand-built malformed order (#458). -/
theorem completeMembers_eq (p : Program) (sd : StructDecl) (ms : List Member) :
    (elabStruct p sd).completeMembers ms = sd.completeMembers ms := by
  simp [StructDecl.completeMembers, elabStruct]

theorem defaultMembers_eq (p : Program) (sd : StructDecl) :
    (elabStruct p sd).defaultMembers = sd.defaultMembers := by
  simp [StructDecl.defaultMembers, elabStruct, Option.map_map, Function.comp_def]

theorem completeOrder_eq (p : Program) : (elabProgram p).completeOrder = p.completeOrder := by
  have visit (d : Decl) : (match d with
      | .func _ => true
      | .struct i ms => (p.structs.map (elabStruct (withLent p))).toArray[i]?.any (fun (sd : StructDecl) => sd.completeMembers ms)) =
      (match d with | .func _ => true | .struct i ms => p.structs.toArray[i]?.any (fun (sd : StructDecl) => sd.completeMembers ms)) := by
    cases d with
    | func _ => rfl
    | struct i ms => simp [Option.any_map, completeMembers_eq]
  simp only [Program.completeOrder, elabProgram, List.length_map, List.size_toArray]
  congr 2
  funext d
  exact visit d

theorem declOrder_eq (p : Program) : (elabProgram p).declOrder = p.declOrder := by
  have order_eq : (elabProgram p).order = p.order := rfl
  simp only [Program.declOrder, completeOrder_eq, order_eq]
  split
  · rfl
  · simp [elabProgram, List.zip_map_right, Function.comp_def, defaultMembers_eq]

end DeclPreservation

end MojoGrimoire.Check
