import MojoGrimoireProofs.Check.ConstructedReads

/-!
The type that the form of an operand suggests is read from the state, and so
is the place that an operation borrows: neither changes what the checker
knows.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core CallInput TypeCleanup

local macro_rules | `(tactic| reads_leaf) => `(tactic| first
  | exact type_readonly _ _
  | exact (Preserves.get.bind fun _ => Preserves.pure _ : ReadOnly (findVar _)))

/-- A call whose result holds no pointer gives the type declared for it. -/
theorem settledResult_plain (prog : Program) (e : Expr) {t : Option Ty} (h : t.any holdsPointer = false) :
    settledResult prog e t = pure t := by
  simp [settledResult, h]

local macro_rules | `(tactic| reads_leaf) => `(tactic| exact settledResult_readonly _ _ _)

mutual
/-- The form of an operand gives its type from the state. -/
theorem formTy_readonly (prog : Program) (inside : Bool) : (e : Expr) → ReadOnly (operandTy.formTy prog inside e)
  | .call f args => by
    have bound := rangeElem_readonly prog args
    have forms := formTys_readonly prog inside args
    cases args with
    | nil => simp only [operandTy.formTy]; reads
    | cons a rest =>
      have first := argumentTy_readonly prog a
      cases rest <;> (simp only [operandTy.formTy]; reads)
  | .binary op a b => by
    have left := formTy_readonly prog inside a
    have right := formTy_readonly prog inside b
    simp only [operandTy.formTy]
    reads
  | .unary op a => by
    have inner := formTy_readonly prog inside a
    cases op <;> (simp only [operandTy.formTy]; reads)
  | .list t es => by
    cases es with
    | nil => cases t <;> (simp only [operandTy.formTy]; reads)
    | cons e rest =>
      have head := formTy_readonly prog inside e
      have tail := fun u => sameTy_readonly prog inside u rest
      unfold operandTy.formTy
      reads
      all_goals (rename Expr.list _ _ = _ => same; cases same <;> first | assumption | exact tail _)
  | .withDrops e .. => by simp only [operandTy.formTy]; exact formTy_readonly prog inside e
  | .callValue f _ _ => by cases f <;> (simp only [operandTy.formTy]; reads)
  | .int _ | .num _ | .bool _ | .str _ | .place _ | .copy _ | .transfer _ | .method .. | .listInit ..
  | .temp .. | .funRef _ => by simp only [operandTy.formTy]; reads
  termination_by e => (sizeOf e, 0)

/-- So does the form of an argument. -/
theorem argumentTy_readonly (prog : Program) (e : Expr) : ReadOnly (operandTy.argumentTy prog e) := by
  unfold operandTy.argumentTy
  exact readonly_try (formTy_readonly prog true e) fun _ => Preserves.pure _
  termination_by (sizeOf e, 1)

/-- So does the first bound of a range. -/
theorem rangeElem_readonly (prog : Program) : (es : List Expr) → ReadOnly (operandTy.rangeElem prog es)
  | [] => by simp only [operandTy.rangeElem]; reads
  | .list t es :: _ => by
    have inner := rangeElem_readonly prog es
    have first := argumentTy_readonly prog (.list t es)
    unfold operandTy.rangeElem
    split
    · next same => cases same; exact inner
    · next same => cases same; exact inner
    · next same => cases same; dsimp only; reads
    · next same => cases same
  | e@(.int _) :: _ | e@(.num _) :: _ | e@(.bool _) :: _ | e@(.str _) :: _ | e@(.place _) :: _
  | e@(.copy _) :: _ | e@(.transfer _) :: _ | e@(.call ..) :: _ | e@(.callValue ..) :: _
  | e@(.method ..) :: _ | e@(.unary ..) :: _ | e@(.binary ..) :: _ | e@(.listInit ..) :: _
  | e@(.withDrops ..) :: _ | e@(.temp ..) :: _ | e@(.funRef _) :: _ => by
    have first := argumentTy_readonly prog e
    simp only [operandTy.rangeElem]
    reads
    all_goals (subst_vars; exact first)
  termination_by es => (sizeOf es, 0)

/-- So do the elements of a literal that have the type of its first one. -/
theorem sameTy_readonly (prog : Program) (inside : Bool) (u : Option Ty) : (es : List Expr) →
    ReadOnly (operandTy.sameTy prog inside u es)
  | [] => by simp only [operandTy.sameTy]; reads
  | e :: es => by
    have head := formTy_readonly prog inside e
    have tail := sameTy_readonly prog inside u es
    simp only [operandTy.sameTy]
    reads
  termination_by es => (sizeOf es, 0)

/-- So do the operands of an operation on literals. -/
theorem formTys_readonly (prog : Program) (inside : Bool) : (es : List Expr) →
    ReadOnly (operandTy.formTys prog inside es)
  | [] => by simp only [operandTy.formTys]; reads
  | e :: es => by
    have head := formTy_readonly prog inside e
    have tail := formTys_readonly prog inside es
    simp only [operandTy.formTys]
    reads
  termination_by es => (sizeOf es, 0)
end

/-- The type of an operand is read from the state. -/
theorem operandTy_readonly (prog : Program) (e : Expr) : ReadOnly (operandTy prog e) := by
  unfold operandTy
  exact readonly_try (formTy_readonly prog false e) fun _ => Preserves.pure _

/-- Whether an operand is taken from a view that only reads is read from the state. -/
theorem fromReading_readonly (prog : Program) (e : Expr) : ReadOnly (fromReading prog e) := by
  unfold fromReading
  split
  · exact (operandTy_readonly prog _).bind fun _ => Preserves.pure _
  · exact Preserves.pure _

/-- Whether the values in brackets of a callee fit it is read from the state. -/
theorem checkOptions_readonly (prog : Program) (f : Name) (args : List Expr) : ReadOnly (checkOptions prog f args) := by
  have rejects (err : CheckError) : ReadOnly (instThrow err) := by
    refine Preserves.get.bind fun s => ?_
    split
    · exact Preserves.throw _
    · exact Preserves.pure _
  have advice : ReadOnly (do
      if let some (some (.listIter _ (.pointer .reading _))) := (← args.mapM (operandTy prog)).head? then
        instThrow (.violatedConstraint .unknown "MutPointer")) := by
    refine (readonly_mapM _ (operandTy_readonly prog) args).bind fun _ => ?_
    split
    · exact rejects _
    · exact Preserves.pure _
  unfold checkOptions
  split
  · split
    · exact (rejects _).bind fun _ => advice
    · exact advice
  · split
    · exact (rejects _).bind fun _ => Preserves.pure _
    · exact Preserves.pure _

/-- The place that an operation borrows is read from the state. -/
theorem borrowedLoc_readonly (prog : Program) (e : Expr) : ReadOnly (borrowedLoc prog e) := by
  have here := locOf_readonly prog e
  have type := operandTy_readonly prog e
  have shapes := refShapes_reads prog e
  have shown := shownSteps_readonly prog true "$view" e
  have reading := fromReading_readonly prog e
  unfold borrowedLoc viewShapes
  reads

/-- The accesses of the views among the operands are compared, which
changes nothing. -/
theorem checkViewAccess_readonly (prog : Program) (es : List Expr) : ReadOnly (checkViewAccess prog es) := by
  unfold checkViewAccess
  refine (readonly_anyM _ (fun e => (operandTy_readonly prog e).bind fun _ => Preserves.pure _) es).bind fun _ => ?_
  split
  · exact (readonly_mapM _ (borrowedLoc_readonly prog) es).bind fun _ => exclusive_readonly _
  · exact Preserves.pure _

end MojoGrimoire.Check
