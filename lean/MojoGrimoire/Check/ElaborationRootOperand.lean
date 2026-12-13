import MojoGrimoire.Check.ElaborationOperationCleanup

/-!
Direct validation of the actual unary-operand and whole-root copy
schedules. For an explicit copy of an ordinary owned root, successful
reachable source flow checking yields the storage facts needed to check
the lowered expression without any extra initialization premise.
-/

namespace MojoGrimoire.Check.RootCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame

theorem unary_rechecks (ctx : Ctx) (terms : Program) (top : Bool) (op : UnOp) (a : Expr) (after : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty) :
    let d := opDrops ctx.owned (directArgs ctx [a] [true]) after
    let r := elabExpr ctx false a d.2.2
    (checkExprAs terms asRef (.unary op r.out) false target).run s = .ok (t,mid) →
    Available (d.1 ++ d.2.1) mid → mid.phase ≠ .inst →
    ∃ (due : List Place) (out : State), (elabExpr ctx top (.unary op a) after).dropped = due ++ r.dropped ∧
      Consumed due mid out ∧ (checkExprAs terms asRef (elabExpr ctx top (.unary op a) after).out false target).run s = .ok (t,out) := by
  intro d r h ready phase
  rw [elabExpr.eq_4]
  exact opAt_rechecks ctx terms top _ _ _ _ _ _ _ s mid asRef target t (by intro _ _ _ bad; cases bad) (by simp [prePlain, noCall]) h ready phase

theorem copy_root_rechecks (ctx : Ctx) (terms : Program) (top : Bool) (x : Name) (after : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty)
    (normal : ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (value : (checkExprAs terms asRef (.copy (.var x)) false target).run s = .ok (t,mid))
    (wholeRoot : Ready (.var x) mid) (phase : mid.phase ≠ .inst) :
    ∃ (out : State), Consumed (elabExpr ctx top (.copy (.var x)) after).dropped mid out ∧
      (checkExprAs terms asRef (elabExpr ctx top (.copy (.var x)) after).out false target).run s = .ok (t,out) := by
  let d := opDrops ctx.owned [directOf ctx (.place (.var x)) false] after
  have direct : directOf ctx (.place (.var x)) false = ([.var x],false) := by simp [directOf,normal]
  have pre : d.1 = [] := by simp [d,opDrops,direct]
  have post : d.2.1 = ctx.owned.filter (fun p => [Place.var x].contains p && !after.contains p) := by
    simp [d,opDrops,direct,union,outerOnly_filter_var]
  have ready : Available (d.1 ++ d.2.1) mid := by
    rw [pre,post,List.nil_append]
    refine ⟨unique.sublist List.filter_sublist,?_⟩
    intro q mem
    haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
    have eq := (List.mem_filter.mp mem).2
    simp only [Bool.and_eq_true,List.contains_iff_mem,List.mem_singleton] at eq
    have same : q = Place.var x := eq.1
    exact same ▸ wholeRoot
  obtain ⟨due,out,shape,frame,check⟩ := opAt_rechecks ctx terms top (.copy (.var x)) (.copy (.var x))
    (uses ctx.sl (.copy (.var x))) d.1 d.2.1 []
    (elabPlaceSum ctx (.var x) d.2.2 false).1.transferred s mid asRef target t
    (by intro _ _ _ bad; cases bad) (by simp [prePlain, pre]) value ready phase
  rw [elabExpr.eq_7]
  change ∃ _, Consumed _ mid _ ∧ _
  refine ⟨out,?_,check⟩
  simp only [List.append_nil] at shape
  change Consumed (Elaborated.opAt ctx top (.copy (.var x)) (.copy (.var x)) (uses ctx.sl (.copy (.var x))) d.1 d.2.1 [] _).dropped mid out
  rw [shape]
  exact frame

theorem unary_root_rechecks (ctx : Ctx) (terms : Program) (top : Bool) (op : UnOp) (x : Name) (after : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty)
    (normal : ctx.sl.of (.var x) = [.var x])
    (value : (checkExprAs terms asRef (.unary op (.place (.var x))) false target).run s = .ok (t,mid))
    (wholeRoot : Ready (.var x) mid) (phase : mid.phase ≠ .inst) :
    ∃ (out : State), Consumed (elabExpr ctx top (.unary op (.place (.var x))) after).dropped mid out ∧
      (checkExprAs terms asRef (elabExpr ctx top (.unary op (.place (.var x))) after).out false target).run s = .ok (t,out) := by
  let d := opDrops ctx.owned (directArgs ctx [.place (.var x)] [true]) after
  have direct : directArgs ctx [.place (.var x)] [true] = [([.var x],true)] := by
    simp [directArgs,lateValue,directOf,normal]
  have pre : d.1 = [Place.var x].filter (fun p => ctx.owned.contains p && !after.contains p) := by
    simp [d,opDrops,direct,union,outerOnly_filter_singleton]
  have post : d.2.1 = [] := by
    simp [d,opDrops,direct,union]
    simp [outerOnly]
  have available : Available (d.1 ++ d.2.1) mid := by
    rw [pre,post,List.append_nil]
    refine ⟨List.Nodup.sublist List.filter_sublist (by simp),?_⟩
    intro q mem
    have same := List.mem_singleton.mp (List.mem_filter.mp mem).1
    exact same ▸ wholeRoot
  obtain ⟨due,out,shape,frame,check⟩ := unary_rechecks ctx terms top op (.place (.var x)) after s mid asRef target t value available phase
  have reduced : (elabExpr ctx false (.place (.var x)) d.2.2).dropped = [] := rfl
  change _ = due ++ (elabExpr ctx false (.place (.var x)) d.2.2).dropped at shape
  rw [reduced,List.append_nil] at shape
  exact ⟨out,shape ▸ frame,check⟩

/-- A successful source copy on reachable flow directly validates after last-use
rewriting. Its binding may have arbitrary histories of writes to fields. -/
theorem accepted_copy_rechecks (ctx : Ctx) (terms : Program) (top : Bool) (x : Name) (after : List Place)
    (s mid : State) (asRef : Bool) (target : Option Place) (t : Ty)
    (normal : ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (v : VarState) (scope : visible x s = some v) (owned : v.access = .owned)
    (flow : s.phase = .flow) (reachable : s.live = true)
    (source : (checkExprAs terms asRef (.copy (.var x)) false target).run s = .ok (t,mid)) :
    ∃ out, Consumed (elabExpr ctx top (.copy (.var x)) after).dropped s out ∧
      (checkExprAs terms asRef (elabExpr ctx top (.copy (.var x)) after).out false target).run s = .ok (t,out) := by
  obtain ⟨stable,u,m,p⟩ := copy_readable terms s mid x v t asRef target scope owned flow reachable source
  subst mid
  have name : v.name = x := by simpa using List.find?_some scope
  have shape : v = readable x v.ty v.held v.touched := by cases v; simp_all [readable]
  have ready : Ready (.var x) s := ⟨x,v.ty,v.held,v.touched,rfl,scope.trans (congrArg some shape)⟩
  exact copy_root_rechecks ctx terms top x after s s asRef target t normal unique source ready (by simp [flow])

theorem mem_copy_drops (ctx : Ctx) (x : Name) (after : List Place) (q : Place)
    (normal : ctx.sl.of (.var x) = [.var x]) :
    q ∈ (elabExpr ctx false (.copy (.var x)) after).dropped ↔ q = .var x ∧ q ∈ ctx.owned ∧ q ∉ after := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  have direct : directOf ctx (.place (.var x)) false = ([.var x],false) := by
    simp [directOf,normal]
  rw [elabExpr.eq_7]
  by_cases param : q ∈ ctx.params <;>
    simp [Elaborated.opAt,Elaborated.op,opDrops,direct,splitPost,List.partition_eq_filter_filter,union,param,
      and_comm,and_left_comm,and_assoc,elabPlaceSum,outerOnly_filter_var_mem]

theorem discard_copy (ctx : Ctx) (x : Name) (after : List Place)
    (normal : ctx.sl.of (.var x) = [.var x]) :
    elabStmt ctx (.discard (.copy (.var x))) after = [.discard (elabExpr ctx false (.copy (.var x)) after).out] := by
  haveI : LawfulBEq Place := {eq_of_beq := (Place.beq_iff _ _).mp, rfl := (Place.beq_iff _ _).mpr rfl}
  simp only [elabStmt, elabStmtLive]
  simp only [List.cons.injEq,true_and,dropsAfter,List.isEmpty_nil,ite_true,drops,
    List.map_eq_nil_iff]
  have hnil : List.filter (fun q => (diff
        (dying ctx.sl (.discard (.copy (.var x)))
          ((elabExpr ctx false (.copy (.var x)) after).dropped ++ consumedIn ctx (.copy (.var x)))
          after)
        (retained ctx.sl ctx.mustWrite after (.discard (.copy (.var x))))).contains q) ctx.owned = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q owned
    have exactDrops := mem_copy_drops ctx x after q normal
    simp [dying,usesStmt,uses,normal,indexUses,movesStmt,moves,indexMoves,defs,diff,union,consumedIn,
      consumedIndex,not_and]
    exact fun eq _ absent _ => exactDrops.mpr ⟨eq,owned,absent⟩
  rw [hnil, outerOnly_nil]


/-- Direct preservation for the full single-statement block that discards
an explicit copy. The expression handles the last use, leaving no repeated
destruction at the end of the statement. -/
theorem checked_discard_copy (ctx : Ctx) (terms : Program) (sig : FunDecl) (x : Name) (after : List Place)
    (s mid : State) (normal : ctx.sl.of (.var x) = [.var x]) (unique : ctx.owned.Nodup)
    (v : VarState) (scope : visible x s = some v) (owned : v.access = .owned)
    (flow : s.phase = .flow) (reachable : s.live = true)
    (source : (checkBlock terms sig [.discard (.copy (.var x))]).run s = .ok ((),mid)) :
    ∃ out, Consumed (elabExpr ctx false (.copy (.var x)) after).dropped mid out ∧
      (checkBlock terms sig (elabStmt ctx (.discard (.copy (.var x))) after)).run s = .ok ((),out) := by
  let start := {s with changes := []}
  have singleton (e : Expr) (core : callCore e = false) : (checkBlock terms sig [.discard e]).run s =
      ((checkExprAs terms true e).run start).bind (fun pair => .ok ((),pair.2)) := by
    rw [checkBlock_singleton]
    rw [checkStmt.eq_3 _ _ _ (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)]
    simp only [checkSimple, deadValue, deadCall_of_core terms e core, pure_bind]
    rfl
  have elabCore : callCore (elabExpr ctx false (.copy (.var x)) after).out = false := by
    simp only [elabExpr, Elaborated.opAt, Elaborated.op, withDropsOf]
    repeat' (first | rfl | split)
  rw [singleton _ rfl] at source
  cases run : (checkExprAs terms true (.copy (.var x))).run start with
  | error err => rw [run] at source; contradiction
  | ok pair =>
    obtain ⟨ty,checked⟩ := pair
    rw [run] at source
    change Except.ok (ε := CheckError) ((),checked) = .ok ((),mid) at source
    injection source with equal
    have same := congrArg Prod.snd equal
    change checked = mid at same
    subst checked
    obtain ⟨out,frame,valid⟩ := accepted_copy_rechecks ctx terms false x after start mid true none ty normal unique
      v scope owned flow reachable run
    have stable := (copy_readable terms start mid x v ty true none scope owned flow reachable run).1
    rw [← stable] at frame
    exact ⟨out,frame, by rw [discard_copy ctx x after normal,singleton _ elabCore,valid]; rfl⟩
end MojoGrimoire.Check.RootCleanup
