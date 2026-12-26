import MojoGrimoire.Elab.Origins

/-!
The destinations of a loop exit do not change the slots named by an
expression or introduced by a declaration. A summary can therefore be
built before the surrounding loop supplies its two destinations (#990).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

variable (sl : Slots) (x : Exits)

theorem passed_exits (e : Expr) : Slots.passed {sl with exits := x} e = sl.passed e := by
  cases e <;> rfl

mutual
theorem indexUses_exits (p : Place) : indexUses {sl with exits := x} p = indexUses sl p := by
  cases p <;> simp only [indexUses, indexUses_exits, uses_exits]
termination_by structural p

theorem uses_exits (e : Expr) : uses {sl with exits := x} e = uses sl e := by
  cases e <;> simp only [uses, indexUses_exits, uses_exits, usesList_exits, namedList_exits] <;> rfl
termination_by structural e

theorem usesList_exits (es : List Expr) : usesList {sl with exits := x} es = usesList sl es := by
  cases es <;> simp only [usesList, uses_exits, usesList_exits, passed_exits]
termination_by structural es

theorem namedList_exits (es : List Expr) : namedList {sl with exits := x} es = namedList sl es := by
  cases es <;> simp only [namedList, uses_exits, namedList_exits]
termination_by structural es
end

theorem discardUses_exits (e : Expr) : discardUses {sl with exits := x} e = discardUses sl e := by
  unfold discardUses
  split
  · rfl
  · exact uses_exits ..

mutual
theorem locSlots_exits (prog : Program) (env : TyEnv) (e : Expr) :
    locSlots prog {sl with exits := x} env e = locSlots prog sl env e := by
  cases e <;> simp only [locSlots, originArgs_exits, locSlots_exits] <;> rfl
termination_by structural e

theorem originArgs_exits (prog : Program) (env : TyEnv) (os : List Name)
    (ps : List Param) (es : List Expr) :
    originArgs prog {sl with exits := x} env os ps es = originArgs prog sl env os ps es := by
  cases ps <;> cases es <;> simp only [originArgs, originArgs_exits, locSlots_exits] <;> rfl
termination_by structural es
end

theorem expandPlace_exits (prog : Program) (env : TyEnv) (p : Place) :
    expandPlace prog {sl with exits := x} env p = expandPlace prog sl env p := by
  induction p using expandPlace.induct prog sl env <;> simp only [expandPlace, *]

theorem pointeeOrigins_exits (prog : Program) (env : TyEnv) (p : Place) (m : Name) :
    pointeeOrigins prog {sl with exits := x} env p m = pointeeOrigins prog sl env p m := rfl

theorem openedBy_exits (prog : Program) (env : TyEnv) (os : List Name) (p : Param) (e : Expr) :
    openedBy prog {sl with exits := x} env os p e = openedBy prog sl env os p e := rfl

mutual
theorem refPlaces_exits (prog : Program) (env : TyEnv) (e : Expr) :
    refPlaces prog {sl with exits := x} env e = refPlaces prog sl env e := by
  cases e <;>
    simp only [refPlaces, originPlaces_exits, refPlaces_exits, expandPlace_exits, pointeeOrigins_exits, openedBy_exits]
termination_by structural e

theorem originPlaces_exits (prog : Program) (env : TyEnv) (os : List Name)
    (ps : List Param) (es : List Expr) :
    originPlaces prog {sl with exits := x} env os ps es = originPlaces prog sl env os ps es := by
  cases ps <;> cases es <;>
    simp only [originPlaces, originPlaces_exits, refPlaces_exits, expandPlace_exits, openedBy_exits]
termination_by structural es
end

theorem refSlots_exits (prog : Program) (env : TyEnv) (e : Expr) :
    refSlots prog {sl with exits := x} env e = refSlots prog sl env e := by
  cases e <;> simp only [refSlots, locSlots_exits] <;> rfl

theorem scopeAfter_exits (prog : Program) (env : TyEnv) (s : Stmt) :
    scopeAfter prog {sl with exits := x} env s =
      ({(scopeAfter prog sl env s).1 with exits := x}, (scopeAfter prog sl env s).2) := by
  cases s <;> simp only [scopeAfter, refSlots_exits, refPlaces_exits] <;> rfl

theorem scopeAfter_keeps_exits (prog : Program) (env : TyEnv) (s : Stmt) :
    (scopeAfter prog sl env s).1.exits = sl.exits := by
  cases s <;> rfl

theorem scopeAfter_keeps_raising (prog : Program) (env : TyEnv) (s : Stmt) :
    (scopeAfter prog sl env s).1.raising = sl.raising := by
  cases s <;> rfl

theorem scopeAfter_keeps_returning (prog : Program) (env : TyEnv) (s : Stmt) :
    (scopeAfter prog sl env s).1.returning = sl.returning := by
  cases s <;> rfl

end MojoGrimoire.Elab
