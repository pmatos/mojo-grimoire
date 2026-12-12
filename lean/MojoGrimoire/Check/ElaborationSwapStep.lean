import MojoGrimoire.Check.PrintCases
import MojoGrimoire.Check.ElaborationSwapOps
import MojoGrimoire.Check.EnvCases

/-!
The functions of the expression checker's mutual block (`checkExprAs` and
the checks of places, indices, arguments and literals that it calls) are
the same action under the elaborated program as under the source program.
The proof is by strong induction on the measure the block recurses on, a
value's size and the function's level, packed as `5 * size + level`:
`SwapBelow p n` says that each function agrees on every argument whose
measure is below `n`, and each step here proves one function at measure
`n` from `SwapBelow p n`, by unfolding it once (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

/-- Each function of the expression checker's mutual block gives the same
action under the elaborated program `elabProgram p` as under `p`, on every
argument whose measure, `5 * size + level` with the level of the
function's `termination_by`, is below `n`. -/
structure SwapBelow (p : Program) (n : Nat) : Prop where
  expr : ∀ asRef (e : Expr) late target scalarArg, 5 * sizeOf e < n →
    checkExprAs (elabProgram p) asRef e late target scalarArg = checkExprAs p asRef e late target scalarArg
  typeArg : ∀ e : Expr, 5 * sizeOf e + 1 < n → typeArg (elabProgram p) e = typeArg p e
  typeArgs : ∀ es : List Expr, 5 * sizeOf es + 2 < n → typeArgs (elabProgram p) es = typeArgs p es
  ownArgs : ∀ es : List Expr, 5 * sizeOf es + 2 < n → ownArgs (elabProgram p) es = ownArgs p es
  printArg : ∀ e : Expr, 5 * sizeOf e + 4 < n → printArg (elabProgram p) e = printArg p e
  printArgs : ∀ es : List Expr, 5 * sizeOf es + 3 < n → printArgs (elabProgram p) es = printArgs p es
  literalElems : ∀ es : List Expr, 5 * sizeOf es + 3 < n →
    literalElems (elabProgram p) es = literalElems p es
  lenLiteral : ∀ es : List Expr, 5 * sizeOf es + 3 < n → lenLiteral (elabProgram p) es = lenLiteral p es
  lenFirst : ∀ e : Expr, 5 * sizeOf e + 4 < n → lenFirst (elabProgram p) e = lenFirst p e
  checkOperands : ∀ es : List Expr, 5 * sizeOf es + 2 < n →
    checkOperands (elabProgram p) es = checkOperands p es
  checkIndices : ∀ q : Place, 5 * sizeOf q + 3 < n → checkIndices (elabProgram p) q = checkIndices p q
  indicesOf : ∀ (typed : Bool) (q : Place), 5 * sizeOf q + 2 < n →
    indicesOf (elabProgram p) typed q = indicesOf p typed q
  checkIndex : ∀ base (i : Expr), 5 * sizeOf i + 4 < n →
    checkIndex (elabProgram p) base i = checkIndex p base i
  requireOwnOrigin : ∀ q : Place, 5 * sizeOf q + 1 < n →
    requireOwnOrigin (elabProgram p) q = requireOwnOrigin p q
  typePlace : ∀ q : Place, 5 * sizeOf q < n → typePlace (elabProgram p) q = typePlace p q
  checkArgs : ∀ fit callee load prms (args : List Expr) k m, 5 * sizeOf args + 2 < n →
    checkArgs (elabProgram p) fit callee load prms args k m = checkArgs p fit callee load prms args k m
  checkArg : ∀ fit callee prm load (e : Expr) rest, 5 * sizeOf e + 3 < n →
    checkArg (elabProgram p) fit callee prm load e rest = checkArg p fit callee prm load e rest

/-- Proves that a call made by a function of the mutual block has a smaller
measure than the call it is made in, from the sizes of the constructors, a
bound of a check of `Below`, or the membership of a list. -/
macro "swap_bound" : tactic => `(tactic| (show _ < _; first
  | (simp only [sizeOf_argChecked_le]; omega)
  | (simp <;> omega)
  | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at this ⊢ <;> omega)
  | (have := List.sizeOf_lt_of_mem ‹Subtype _›.property; simp at this ⊢ <;> omega)
  | ((try injections); subst_vars; simp <;> omega)
  | (simp at * <;> omega)
  | (have := Ty.sizeOf_pos ‹Ty›; simp at * <;> omega)))

theorem typePlace_step (p : Program) (q : Place) (h : SwapBelow p (5 * sizeOf q)) :
    typePlace (elabProgram p) q = typePlace p q := by
  cases q with
  | var x => simp only [typePlace_var]
  | field q f =>
    simp only [typePlace_field]
    simp (disch := swap_bound) only [h.typePlace, placeTy_eq]
  | index q i =>
    simp only [typePlace_index]
    simp (disch := swap_bound) only [h.typePlace, h.checkIndex, placeTy_eq, rejectMissingGetter_eq]
  | transferred q =>
    simp only [typePlace_transferred]
    simp (disch := swap_bound) only [h.typePlace, placeTy_eq, byValueIn_eq]

theorem requireOwnOrigin_step (p : Program) (q : Place) (h : SwapBelow p (5 * sizeOf q + 1)) :
    requireOwnOrigin (elabProgram p) q = requireOwnOrigin p q := by
  simp only [requireOwnOrigin]; simp (disch := swap_bound) only [h.typePlace]

theorem indicesOf_step (p : Program) (typed : Bool) (q : Place) (h : SwapBelow p (5 * sizeOf q + 2)) :
    indicesOf (elabProgram p) typed q = indicesOf p typed q := by
  cases q with
  | var x => simp only [indicesOf_atVar]
  | field q f => simp only [indicesOf_atField]; simp (disch := swap_bound) only [h.indicesOf]
  | index q i =>
    simp only [indicesOf_index]
    simp (disch := swap_bound) only [h.indicesOf, h.checkIndex, operandTy_eq, subscript_eq, placeTy_eq,
      rejectMissingGetter_eq]
  | transferred q =>
    simp only [indicesOf_transferred]
    simp (disch := swap_bound) only [h.indicesOf, h.requireOwnOrigin, requireTransferable_eq]

theorem checkIndices_step (p : Program) (q : Place) (h : SwapBelow p (5 * sizeOf q + 3)) :
    checkIndices (elabProgram p) q = checkIndices p q := by
  simp only [checkIndices]; simp (disch := swap_bound) only [throughGetter_eq, h.indicesOf]

theorem checkIndex_step (p : Program) (base : Option Ty) (i : Expr) (h : SwapBelow p (5 * sizeOf i + 4)) :
    checkIndex (elabProgram p) base i = checkIndex p base i := by
  unfold checkIndex; simp (disch := swap_bound) only [h.checkArg, h.expr, returnsRef_eq]

theorem typeArgs_step (p : Program) (es : List Expr) (h : SwapBelow p (5 * sizeOf es + 2)) :
    typeArgs (elabProgram p) es = typeArgs p es := by
  cases es <;> simp only [typeArgs] <;> simp (disch := swap_bound) only [h.typeArg, h.typeArgs]

theorem ownArgs_step (p : Program) (es : List Expr) (h : SwapBelow p (5 * sizeOf es + 2)) :
    ownArgs (elabProgram p) es = ownArgs p es := by
  rw [ownArgs.eq_def, ownArgs.eq_def]
  split <;> simp (disch := swap_bound) only [h.typeArg, h.ownArgs]

theorem checkOperands_step (p : Program) (es : List Expr) (h : SwapBelow p (5 * sizeOf es + 2)) :
    checkOperands (elabProgram p) es = checkOperands p es := by
  rw [checkOperands.eq_def, checkOperands.eq_def]
  split <;> simp (disch := swap_bound) only [h.checkIndices, h.expr, h.checkOperands, placeTy_eq]

theorem printArg_step (p : Program) (e : Expr) (h : SwapBelow p (5 * sizeOf e + 4)) :
    printArg (elabProgram p) e = printArg p e := by
  by_cases hstr : ∃ t, e = .str t
  · obtain ⟨t, rfl⟩ := hstr
    rw [printArg_str, printArg_str]
  · by_cases hw : ∃ (t : Ty) (es : List Expr) (pre early post : List Place),
      e = .withDrops (.list t es) pre early post
    · obtain ⟨t, es, pre, early, post, rfl⟩ := hw
      rw [printArg_wrapped, printArg_wrapped]
      have notStr' : ∀ s : String, (.list t es : Expr) ≠ .str s := fun s he => by cases he
      have notWrapped' : ∀ (u : Ty) (es' : List Expr) (pre early post : List Place),
          (.list t es : Expr) ≠ .withDrops (.list u es') pre early post :=
        fun u es' pre early post he => by cases he
      rw [printArg_value (elabProgram p) notStr' notWrapped',
        printArg_value p notStr' notWrapped']
      simp only [h.expr true (.list t es) true none false (by swap_bound)]
    · have notStr : ∀ t, e ≠ .str t := fun t he => hstr ⟨t, he⟩
      have notWrapped : ∀ t es pre early post, e ≠ .withDrops (.list t es) pre early post :=
        fun t es pre early post he => hw ⟨t, es, pre, early, post, he⟩
      rw [printArg_value (elabProgram p) notStr notWrapped,
        printArg_value p notStr notWrapped]
      rw [h.expr true e true none false (by show 5 * sizeOf e < 5 * sizeOf e + 4; omega)]

theorem printArgs_step (p : Program) (es : List Expr) (h : SwapBelow p (5 * sizeOf es + 3)) :
    printArgs (elabProgram p) es = printArgs p es := by
  cases es with
  | nil => rw [printArgs_nil, printArgs_nil]
  | cons e rest =>
    rw [printArgs_cons, printArgs_cons]
    have hp := h.printArg e (by show 5 * sizeOf e + 4 < 5 * sizeOf (e :: rest) + 3; simp; omega)
    have hs := h.printArgs rest (by show 5 * sizeOf rest + 3 < 5 * sizeOf (e :: rest) + 3; simp; omega)
    simp only [hp, hs]

theorem literalElems_step (p : Program) (es : List Expr) (h : SwapBelow p (5 * sizeOf es + 3)) :
    literalElems (elabProgram p) es = literalElems p es := by
  rw [literalElems.eq_def, literalElems.eq_def]
  split <;> simp (disch := swap_bound) only [h.expr, h.literalElems]

theorem checkArgs_step (p : Program) (fit : Fit) (callee : Name) (load : ArgLoad) (prms : List Param)
    (args : List Expr) (k m : Nat) (h : SwapBelow p (5 * sizeOf args + 2)) :
    checkArgs (elabProgram p) fit callee load prms args k m = checkArgs p fit callee load prms args k m := by
  cases prms with
  | nil =>
    cases args with
    | nil => simp [checkArgs]
    | cons e rest => simp [checkArgs]
  | cons prm prms =>
    cases args with
    | nil => simp [checkArgs]
    | cons e rest =>
      have bound : 5 * sizeOf (argChecked load e) + 3 < 5 * sizeOf (e :: rest) + 2 := by
        have := sizeOf_argChecked_le load e
        simp only [List.cons.sizeOf_spec] at *
        omega
      have tail : 5 * sizeOf rest + 2 < 5 * sizeOf (e :: rest) + 2 := by
        simp only [List.cons.sizeOf_spec]
        omega
      simp only [checkArgs, h.checkArg fit callee prm load (argChecked load e) _ bound,
        h.checkArgs fit callee load prms rest k m tail, h.ownArgs rest (by omega)]

theorem lenLiteral_step (p : Program) (es : List Expr) (h : SwapBelow p (5 * sizeOf es + 3)) :
    lenLiteral (elabProgram p) es = lenLiteral p es := by
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  cases es <;> simp only [lenLiteral] <;> simp (disch := swap_bound) only [h.ownArgs, h.lenFirst, h.checkArgs,
    declarableTy_eq, typeError_names _ _ names, firstElemLocs_eq, recheckLocs_eq]

theorem lenFirst_step (p : Program) (e : Expr) (h : SwapBelow p (5 * sizeOf e + 4)) :
    lenFirst (elabProgram p) e = lenFirst p e := by
  rw [lenFirst.eq_def, lenFirst.eq_def]
  split <;> simp (disch := swap_bound) only [h.lenLiteral, h.expr]

theorem typeArg_step (p : Program) (e : Expr) (h : SwapBelow p (5 * sizeOf e + 1)) :
    typeArg (elabProgram p) e = typeArg p e := by
  rw [typeArg.eq_def, typeArg.eq_def]
  split
  · simp (disch := swap_bound) only [h.typeArg]
  · rw [holdsStrOrRange_eq]
    split
    · split <;> simp (disch := swap_bound) only [h.typeArgs, h.typeArg]
    · split <;> simp (disch := swap_bound) only [h.typePlace, h.typeArgs, h.expr, placeTy_eq]

theorem checkArg_step (p : Program) (fit : Fit) (callee : Name) (prm : Param) (load : ArgLoad) (e : Expr)
    (rest : Option (CheckError → CheckM Unit)) (h : SwapBelow p (5 * sizeOf e + 3)) :
    checkArg (elabProgram p) fit callee prm load e rest = checkArg p fit callee prm load e rest := by
  rw [checkArg.eq_def, checkArg.eq_def]
  split
  · simp (disch := swap_bound) only [h.checkIndices, h.typeArg, passPlaceArg_eq]
  · simp (disch := swap_bound) only [rejectTypeName_eq, rejectIntElems_eq, h.typePlace, h.expr, h.typeArgs, literalElem_eq,
      h.checkArgs, recheckLocs_eq, finishGetterLoads_eq, nestedLocs_eq, h.ownArgs]
  · simp (disch := swap_bound) only [h.checkIndices, h.requireOwnOrigin, passTransferArg_eq]
  · rw [passExprArg_eq]
    cases e <;> first | (exfalso; solve_by_elim) | simp (disch := swap_bound) only [h.expr, h.typeArg]

end MojoGrimoire.Check.SwapPreservation
