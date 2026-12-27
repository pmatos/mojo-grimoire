import MojoGrimoire.Elab.Assign

/-!
A statement reads future writes only to decide which parts to retain
(#1004). Its operands, including indices and subscripts read late, do
not depend on those writes. Thus an assignment needs only the writes
relevant to the parts it defines.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

namespace MustCtx

variable (ctx : Ctx) (w : List Place)

mutual
theorem consumed (e : Expr) (b : Bool) :
    consumedIn { ctx with mustWrite := w } e b = consumedIn ctx e b := by
  cases e <;> simp only [consumedIn, consumed, list, index] <;> rfl
termination_by structural e

theorem list (es : List Expr) (b : Bool) :
    consumedList { ctx with mustWrite := w } es b = consumedList ctx es b := by
  cases es <;> simp only [consumedList, consumed, list]
termination_by structural es

theorem index (p : Place) (b : Bool) :
    consumedIndex { ctx with mustWrite := w } p b = consumedIndex ctx p b := by
  cases p <;> simp only [consumedIndex, consumed, index]
termination_by structural p
end

theorem direct (e : Expr) (b : Bool) :
    directOf { ctx with mustWrite := w } e b = directOf ctx e b := by
  induction e, b using directOf.induct ctx <;> simp_all only [directOf] <;> rfl

theorem args (es : List Expr) (ms : List Bool) :
    directArgs { ctx with mustWrite := w } es ms = directArgs ctx es ms := by
  induction es, ms using directArgs.induct <;> simp_all only [directArgs, direct ctx w]

theorem compared (es : List Expr) (ms : List Bool) :
    comparedArgs { ctx with mustWrite := w } es ms = comparedArgs ctx es ms := by
  simp only [comparedArgs, args ctx w]
  rfl

theorem called (p : Place) (m : Name) (es : List Expr) (ms : List Bool) :
    methodArgs { ctx with mustWrite := w } p m es ms = methodArgs ctx p m es ms := by
  simp only [methodArgs, args ctx w, compared ctx w]

theorem places (es : List Expr) :
    placeUses { ctx with mustWrite := w } es = placeUses ctx es := by
  induction es <;> simp_all only [placeUses, direct ctx w]

theorem transferred (e : Expr) :
    transferredIn { ctx with mustWrite := w } e = transferredIn ctx e := by
  simp only [transferredIn, consumed ctx w]

theorem load : loadUses { ctx with mustWrite := w } = loadUses ctx := by
  funext e
  cases e <;> simp only [loadUses, places ctx w] <;> rfl

theorem laterUses (es : List Expr) :
    lateUses { ctx with mustWrite := w } es = lateUses ctx es := by
  simp only [lateUses, places ctx w]
  rfl

theorem held (es : List Expr) (ps : List Param) :
    mutHeld { ctx with mustWrite := w } es ps = mutHeld ctx es ps := by
  have h (e : Expr) : mutUse { ctx with mustWrite := w } e = mutUse ctx e := by
    cases e <;> simp only [mutUse, laterUses ctx w]
  induction es generalizing ps <;> cases ps <;> simp_all only [mutHeld]

theorem backs (es : List Expr) (ps : List Param) :
    backReads { ctx with mustWrite := w } es ps = backReads ctx es ps := by
  induction es generalizing ps <;> cases ps <;> simp_all only [backReads, places ctx w]

theorem keeps (e : Expr) : getterKeeps { ctx with mustWrite := w } e = getterKeeps ctx e := rfl

theorem op : opKeep { ctx with mustWrite := w } = opKeep ctx := by
  funext e
  simp only [opKeep, direct ctx w]
  rfl

theorem inTurn (c : Ctx) (e : Expr) : { c with mustWrite := w }.inTurn e = c.inTurn e := rfl

theorem plain (c : Ctx) : { c with mustWrite := w }.plain = { c.plain with mustWrite := w } := by
  unfold Ctx.plain; split <;> rfl

theorem valueOf (c : Ctx) (e : Expr) :
    { c with mustWrite := w }.valueOf e = { c.valueOf e with mustWrite := w } := rfl

theorem stored (c : Ctx) (last : Bool) (e : Expr) :
    { c with mustWrite := w }.stored last e = { c.stored last e with mustWrite := w } := rfl

theorem bound (c : Ctx) : { c with mustWrite := w }.bound = { c.bound with mustWrite := w } := rfl

theorem elements (es : List Expr) (pre : List Place) :
    elementDrops { ctx with mustWrite := w } es pre = elementDrops ctx es pre := by
  simp only [elementDrops, operandLoads, load ctx w]
  rfl

mutual
theorem expr (c : Ctx) (top : Bool) (e : Expr) (after : List Place) :
    elabExpr { c with mustWrite := w } top e after = elabExpr c top e after := by
  have copies (src : Expr) (es : List Expr) (pre : List Place) :
      copyDrops { c with mustWrite := w } src es pre = copyDrops c src es pre := by
    simp only [copyDrops, copyGroups, pendingLoads, operandLoads, load c w]
    rfl
  have first (src : Expr) (es : List Expr) (pre : List Place) :
      copiesFirst { c with mustWrite := w } src es pre = copiesFirst c src es pre := by
    simp only [copiesFirst, operandLoads, load c w]
    rfl
  have turns (src : Expr) (es : List Expr) (order : OperandOrder) :
      refFirst { c with mustWrite := w } src es order = refFirst c src es order := rfl
  cases e <;> simp only [elabExpr, turns, expr c, ops c, late c, placeSum c, wrapped c, args c w, compared c w, called c w, direct c w,
    held c w, backs c w, transferred c w, places c w, copies, first, elements c w, op c w, inTurn w c, firstLoadUses, secondLoadUses, laterLoadUses,
    load c w, laterUses c w] <;> rfl
termination_by structural e

theorem ops (c : Ctx) (es : List Expr) (after held : List Place) (copies : List (List Place))
    {order : OperandOrder} {backs : List (Option (List Place))} {live : List Place}
    {turns : List Bool} :
    elabOps { c with mustWrite := w } es after held copies order backs live turns =
      elabOps c es after held copies order backs live turns := by
  cases es <;> simp only [elabOps, expr c, ops c, places c w, argLoads, load c w,
    laterUses c w, keeps c w, inTurn w c, plain w c, expr c.plain,
    late c.plain, valueOf w c, expr (c.valueOf _)] <;> rfl
termination_by structural es

theorem late (c : Ctx) (e : Expr) (after held due : List Place) :
    elabLate { c with mustWrite := w } e after held due = elabLate c e after held due := by
  cases e <;> simp only [elabLate, getterPlan, ops c, late c, wrapped c, places c w, args c w, transferred c w,
    elements c w] <;> rfl
termination_by structural e

theorem wrapped (c : Ctx) (x : Expr) (pre early post after held due : List Place) :
    elabWrapped { c with mustWrite := w } x pre early post after held due =
      elabWrapped c x pre early post after held due := by
  cases x with
  | place p =>
    cases p <;> simp only [elabWrapped, elemPlan, getterPlan, elemOut, expr c, late c, placeSum c, places c w,
      args c w, keeps c w, transferred c w] <;> rfl
  | _ => simp only [elabWrapped, transferred c w] <;> rfl
termination_by structural x

theorem placeSum (c : Ctx) (p : Place) (after : List Place) (b : Bool) :
    elabPlaceSum { c with mustWrite := w } p after b = elabPlaceSum c p after b := by
  cases p with
  | index q i =>
    simp only [elabPlaceSum, placeSum c,
      expr { c with owned := union c.owned (tempsIn i).reverse, indexOwned := true }]
    rfl
  | deref _ _ => simp only [elabPlaceSum, expr c]
  | _ => simp only [elabPlaceSum, placeSum c]
termination_by structural p
end

theorem place (c : Ctx) (p : Place) (after : List Place) (b : Bool) :
    elabPlace { c with mustWrite := w } p after b = elabPlace c p after b := by
  simp only [elabPlace, placeSum w c]

theorem printArgs (as : List Expr) (after : List Place) :
    elabPrintArgs { ctx with mustWrite := w } as after = elabPrintArgs ctx as after := by
  have ops (xs : List Expr) (a : List Place) :
      elabPrintOps { ctx with mustWrite := w } as a xs = elabPrintOps ctx as a xs := by
    induction xs <;> simp_all only [elabPrintOps, places ctx w, expr w ctx, late w ctx,
      laterLoadUses, load ctx w] <;> rfl
  have kept : getterKeeps { ctx with mustWrite := w } = getterKeeps ctx := funext (keeps ctx w)
  simp only [elabPrintArgs, ops, places ctx w, kept]

theorem ret : elabReturn { ctx with mustWrite := w } = elabReturn ctx := by
  funext e
  have unread : copyUnread { ctx with mustWrite := w } e = copyUnread ctx e := rfl
  cases e <;> simp only [elabReturn, unread, op ctx w, place w ctx, valueOf w ctx, expr w (ctx.valueOf _)]

theorem moved (s : Stmt) :
    partlyMoved { ctx with mustWrite := w } s = partlyMoved ctx s := by
  cases s <;> simp only [partlyMoved, consumed ctx w, list ctx w, index ctx w]

theorem borrow (e : Expr) (b : Bool) :
    borrowOf { ctx with mustWrite := w } e b = borrowOf ctx e b := by
  induction e, b using borrowOf.induct <;> simp_all only [borrowOf]

theorem borrowed (es : List Expr) (ms : List Bool) :
    borrowArgs { ctx with mustWrite := w } es ms = borrowArgs ctx es ms := by
  induction es, ms using borrowArgs.induct <;> simp_all only [borrowArgs, borrow ctx w]

theorem build : buildInPlace { ctx with mustWrite := w } = buildInPlace ctx := by
  funext p e out
  cases e <;> simp only [buildInPlace, buildPlaces, byRefPlaces, borrowed ctx w] <;> rfl

theorem built : buildPlaces { ctx with mustWrite := w } = buildPlaces ctx := by
  funext e
  cases e <;> simp only [buildPlaces, byRefPlaces, borrowed ctx w] <;> rfl

theorem lateIndices (g : Bool) (p : Place) :
    lateIndexSlots { ctx with mustWrite := w } g p = lateIndexSlots ctx g p := by
  have loads : loadPlaces { ctx with mustWrite := w } = loadPlaces ctx := rfl
  induction p using lateIndexSlots.induct (ctx := ctx) (getters := g) <;> simp_all only [lateIndexSlots] <;> rfl

/-- An assignment sees only which parts stay with their variable. -/
theorem assign (p : Place) (e : Expr) (after : List Place)
    (h : retained ctx.sl w after (.assign p e) = retained ctx.sl ctx.mustWrite after (.assign p e)) :
    elabAssign { ctx with mustWrite := w } p e after = elabAssign ctx p e after := by
  have old : oldKept { ctx with mustWrite := w } p e = oldKept ctx p e := rfl
  have last : copiesLast { ctx with mustWrite := w } p e = copiesLast ctx p e := rfl
  simp only [elabAssign, elabAssignWith, old, h, place w ctx, last, stored w ctx, expr w (ctx.stored _ _),
    consumed ctx w, index ctx w,
    moved ctx w, build ctx w, built ctx w, lateIndices ctx w]
  rfl

end MustCtx

end MojoGrimoire.Elab
