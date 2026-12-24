import MojoGrimoire.Check.Elaboration

/-!
At the last use of a whole owned slot, explicit destruction takes the
slot from initialized to moved. Hidden temporary cells move in the
opposite direction when their value is filled. The type and flow checker
performs these transitions without disturbing any other visible slot. The
body checker accepts a generated strict destruction in any parameterless
function whose sole declaration takes a managed value from a nullary call.
-/

namespace MojoGrimoire.Check.SlotPreservation

open MojoGrimoire.Core

/-- A strict or conditional destruction of an initialized whole slot
succeeds in the type and flow phases. Its exact resulting checker state
records one move and leaves all other slots and checker fields untouched. -/
theorem drop_whole (p : Program) (s : State) (x : Name) (t : Ty) (a : Access) (pre post : List VarState)
    (skip : ∀ v ∈ pre, v.name ≠ x) (own : a = .owned ∨ a = .mutable) (stage : s.phase ≠ .inst) (conditional : Bool) :
    (checkDrop p (.var x) conditional).run {s with vars := pre ++ whole x t a :: post} =
       .ok ((), {s with vars := pre ++ vacant x t [[]] a :: post}) := by
  have ph : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (stage h)
  have absent : pre.find? (·.name == x) = none := by simpa using skip
  have found : (lookup x).run {s with vars := pre ++ whole x t a :: post} =
      pure (whole x t a, {s with vars := pre ++ whole x t a :: post}) := by
    simp [lookup, findVar, whole, absent]
  simp [checkDrop, dropCall, noOwnOrigin, placeTy, splitPlace, splitPlace.indexed, ph, found]
  rcases own with rfl | rfl <;> simp [whole, initialized, Access.canChange, checkPartEnd, cannotEndPart, cannotEnd, partlyBuilt,
    atOrBelow, partsWithin, below, markMoved, touchedAfterMove, splitPlace, setVar, initPart, uninitialize, partTy,
    lookup, findVar, absent]
  all_goals
    change pure ((), {s with vars := setVar.go (vacant x t [[]] _) (pre ++ whole x t _ :: post)}) = _
    rw [replace_visible (whole x t _) (vacant x t [[]] _) rfl pre post skip]
    rfl

/-- Conditional cleanup on an empty slot succeeds and keeps it empty. The
move record grows exactly as on the path on which a value was present. -/
theorem dropIfPresent_vacant (p : Program) (s : State) (x : Name) (t : Ty) (a : Access) (pre post : List VarState)
    (moves : List Path) (skip : ∀ v ∈ pre, v.name ≠ x) (own : a = .owned ∨ a = .mutable) (stage : s.phase ≠ .inst) :
    (checkDrop p (.var x) true).run {s with vars := pre ++ vacant x t moves a :: post} =
       .ok ((), {s with vars := pre ++ vacant x t ([] :: moves) a :: post}) := by
  have ph : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (stage h)
  have absent : pre.find? (·.name == x) = none := by simpa using skip
  have found : (lookup x).run {s with vars := pre ++ vacant x t moves a :: post} =
      pure (vacant x t moves a, {s with vars := pre ++ vacant x t moves a :: post}) := by
    simp [lookup, findVar, vacant, absent]
  simp [checkDrop, dropCall, noOwnOrigin, placeTy, splitPlace, splitPlace.indexed, ph, found]
  rcases own with rfl | rfl <;> simp [vacant, Access.canChange, checkPartEnd, cannotEndPart, cannotEnd, partlyBuilt,
    atOrBelow, partsWithin, below, markMoved, touchedAfterMove, splitPlace, setVar, initPart, uninitialize, partTy,
    lookup, findVar, absent]
  all_goals
    change pure ((), {s with vars := setVar.go (vacant x t ([] :: moves) _) (pre ++ vacant x t moves _ :: post)}) = _
    rw [replace_visible (vacant x t moves _) (vacant x t ([] :: moves) _) rfl pre post skip]
    rfl

/-- On a reachable path the flow pass rejects a strict destruction of a blank slot,
including after an earlier destruction. -/
theorem drop_vacant_rejects (p : Program) (s : State) (x : Name) (t : Ty) (a : Access) (pre post : List VarState)
    (moves : List Path) (skip : ∀ v ∈ pre, v.name ≠ x) (own : a = .owned ∨ a = .mutable) (phase : s.phase = .flow)
    (live : s.live = true) :
    (checkDrop p (.var x) false).run {s with vars := pre ++ vacant x t moves a :: post} =
       .error (.uninitializedUse (.var x)) := by
  have absent : pre.find? (·.name == x) = none := by simpa using skip
  have found : (lookup x).run {s with vars := pre ++ vacant x t moves a :: post} =
      pure (vacant x t moves a, {s with vars := pre ++ vacant x t moves a :: post}) := by
    simp [lookup, findVar, vacant, absent]
  have ph : (s.phase == .inst) = false := by rw [phase]; rfl
  simp [checkDrop, dropCall, noOwnOrigin, placeTy, splitPlace, splitPlace.indexed, ph, found]
  rcases own with rfl | rfl <;> simp [vacant, initialized, flowThrow, flowThrowAt, flowCheckAt, phase, live,
    show (Phase.flow == Phase.flow) = true from rfl, show (Stage.uses == Stage.uses) = true from rfl]
  all_goals rfl

/-- Any generated cell can be filled and then destroyed, at any type, with
the exact before-and-after checker states in an arbitrary surrounding scope. -/
theorem fill_then_drop (p : Program) (s : State) (k : Nat) (t : Ty) (pre post : List VarState)
    (skip : ∀ v ∈ pre, v.name ≠ tempName k) (stage : s.phase ≠ .inst) :
    (do let _ ← checkTemp (tempName k) t; checkDrop p (.var (tempName k)) false).run
      {s with vars := pre ++ vacant (tempName k) t [] :: post} =
      .ok ((), {s with vars := pre ++ vacant (tempName k) t [[]] :: post}) := by
  simp only [StateT.run_bind, fill_vacant _ _ _ _ _ _ (MojoGrimoire.Elab.isTempName_tempName k) skip]
  exact drop_whole p s (tempName k) t .owned pre post skip (.inl rfl) stage false

/-- A successful declaration introduces the corresponding whole or blank
owned slot at the head of the variables. Other effects of checking the
initializer belong to the remaining state. -/
theorem declared_slot (p : Program) (sig : FunDecl) (s after : State) (x : Name) (t : Ty) (init : Option Expr)
    (named : x ≠ "_") (ok : (checkSimple p sig (.decl x t init)).run s = .ok ((), after)) :
    ∃ rest, after.vars = (if init.isSome then whole x t else vacant x t []) :: rest := by
  rw [checkSimple_decl p sig x t init named] at ok
  cases init with
  | none => exact pushed_slot (checkDeclInput p x t none) (vacant x t []) s after ok
  | some e => exact pushed_slot (checkDeclInput p x t (some e)) (whole x t) s after ok

/-- Appending a strict or conditional destruction after any accepted initialized
declaration succeeds in both body-checking phases and moves exactly that slot. -/
theorem check_decl_then_drop (p : Program) (sig : FunDecl) (s after : State) (x : Name) (t : Ty) (e : Expr)
    (named : x ≠ "_") (ok : (checkSimple p sig (.decl x t (some e))).run s = .ok ((), after)) (stage : after.phase ≠ .inst)
    (conditional : Bool) :
    (do checkSimple p sig (.decl x t (some e)); checkDrop p (.var x) conditional).run s =
      .ok ((), {after with vars := vacant x t [[]] :: after.vars.tail}) := by
  obtain ⟨rest, shape⟩ := declared_slot p sig s after x t (some e) named ok
  change after.vars = whole x t :: rest at shape
  rw [StateT.run_bind, ok]
  change (checkDrop p (.var x) conditional).run after = _
  have dropped := drop_whole p after x t .owned [] rest (by simp) (.inl rfl) stage conditional
  have same : {after with vars := [] ++ whole x t :: rest} = after := by simp [← shape]
  rw [same] at dropped
  simpa only [shape, List.nil_append, List.tail_cons] using dropped

/-- A blank declaration returned by the source or elaborated checker can be
filled and destroyed when its name is a generated temporary. -/
theorem check_decl_fill_drop (p : Program) (sig : FunDecl) (s after : State) (k : Nat) (t : Ty)
    (ok : (checkSimple p sig (.decl (tempName k) t none)).run s = .ok ((), after)) (stage : after.phase ≠ .inst) :
    (do checkSimple p sig (.decl (tempName k) t none); let _ ← checkTemp (tempName k) t
        checkDrop p (.var (tempName k)) false).run s =
      .ok ((), {after with vars := vacant (tempName k) t [[]] :: after.vars.tail}) := by
  obtain ⟨rest, shape⟩ := declared_slot p sig s after (tempName k) t none (tempName_ne_discard k) ok
  change after.vars = vacant (tempName k) t [] :: rest at shape
  rw [StateT.run_bind, ok]
  change (do let _ ← checkTemp (tempName k) t; checkDrop p (.var (tempName k)) false).run after = _
  have dropped := fill_then_drop p after k t [] rest (by simp) stage
  have same : {after with vars := [] ++ vacant (tempName k) t [] :: rest} = after := by simp [← shape]
  rw [same] at dropped
  simpa only [shape, List.nil_append, List.tail_cons] using dropped

/-- A one-statement block resets the operand change history and checks the statement. -/
theorem checkBlock_singleton (p : Program) (sig : FunDecl) (s : State) (stmt : Stmt) :
    (checkBlock p sig [stmt]).run s = (checkStmt p sig stmt).run {s with changes := []} := by
  simp only [checkBlock, bind_pure_comp]
  change (do let pair ← (checkStmt p sig stmt).run {s with changes := []}; pure ((), pair.2)) = _
  cases h : (checkStmt p sig stmt).run {s with changes := []} with
  | error err => rfl
  | ok pair => rcases pair with ⟨_, mid⟩; rfl

/-- A real block that accepts an initialized declaration still checks after a
strict destruction of the new slot is appended. Each statement resets its operands. -/
theorem checkBlock_decl_drop (p : Program) (sig : FunDecl) (s after : State) (x : Name) (t : Ty) (e : Expr)
    (named : x ≠ "_") (ok : (checkBlock p sig [.decl x t (some e)]).run s = .ok ((), after)) (stage : after.phase ≠ .inst) :
    (checkBlock p sig [.decl x t (some e), .drop (.var x)]).run s =
      .ok ((), {after with changes := [], vars := vacant x t [[]] :: after.vars.tail}) := by
  have src := ok
  rw [checkBlock_singleton] at src
  simp only [checkStmt] at src
  obtain ⟨rest, hv⟩ := declared_slot p sig _ after x t (some e) named src
  change after.vars = whole x t :: rest at hv
  change (checkBlock p sig ([.decl x t (some e)] ++ [.drop (.var x)])).run s = _
  rw [checkBlock_append, StateT.run_bind, ok]
  change (checkBlock p sig [.drop (.var x)]).run after = _
  rw [checkBlock_singleton]
  have dropStmt : checkStmt p sig (.drop (.var x)) = checkDrop p (.var x) false := by
    rw [checkStmt]
    · rfl
    · intro _ _ _ h; cases h
    · intro _ _ h; cases h
  rw [dropStmt]
  have dropped := drop_whole p {after with changes := []} x t .owned [] rest (by simp) (.inl rfl) stage false
  have same : {{after with changes := []} with vars := [] ++ whole x t :: rest} = {after with changes := []} := by simp [← hv]
  rw [same] at dropped
  simpa only [hv, List.tail_cons, List.nil_append] using dropped

open MojoGrimoire.Elab

/-- A nullary call returns no reference into a parameter, since a reference
needs an origin argument. -/
theorem locSlots_nullary (ctx : Ctx) (f : Name) :
    locSlots ctx.prog ctx.sl ctx.env (.call f []) = [] := by
  unfold locSlots
  split <;> simp [originArgs]

/-- No slot is kept by the reference a nullary call returns. -/
theorem keptSlots_nullary (ctx : Ctx) (f : Name) : keptSlots ctx (.call f []) = [] := by
  simp [keptSlots, locSlots_nullary]

/-- A terminal declaration from a zero-argument call inserts a strict destruction
when its result is the only owned slot. -/
theorem elab_terminal_call (ctx : Ctx) (x f : Name) (t : Ty) (named : x ≠ "_")
    (onlyOwned : ctx.owned = [.var x]) (hparts : ctx.sl.parts = []) :
  elabStmt ctx (.decl x t (some (.call f []))) [] = [.decl x t (some (.call f [])), .drop (.var x)] := by
  simp [elabStmt, elabStmtLive, elabExpr, elabOps, Elaborated.opAt, Elaborated.op, withDropsOf, splitPost,
    opDrops, directArgs, dying, usesStmt, usesOpt, uses, usesList, movesStmt, moves, movesList,
    defs, consumedIn, consumedList, partlyMoved, union, diff, drops, dropsAfter,
    keptSlots_nullary, onlyOwned, hparts, MojoGrimoire.Elab.Slots.partsUnder, named]
  simp [MojoGrimoire.Elab.belowPlace, retained, splitPlace, outerOnly]
  show Place.beq (Place.var x) (Place.var x) = true
  rw [Place.beq_iff]

/-- Elaboration of a parameterless function whose sole statement creates an
unused managed local from a nullary call adds exactly one strict destruction. -/
theorem elabFun_single_call (p : Program) (fd : FunDecl) (x f : Name) (t : Ty) (named : x ≠ "_")
    (pars : fd.params = [])
    (body : fd.body = [.decl x t (some (.call f []))]) (managed : needsDrop t = true) :
    (elabFun p fd).body = [.decl x t (some (.call f [])), .drop (.var x)] := by
  have tmp : (tempBlock p (paramEnv fd.params) 0 fd.body).1 = fd.body := by
    simp [body, tempBlock, tempStmt, tempExpr, MojoGrimoire.Elab.tempArgs,
      MojoGrimoire.Elab.wrapLateGetters, withTemps, tempDecls]
  have resNone : fd.resultOut = none := by simp [FunDecl.resultOut, pars]
  have partsNil : assignedParts p (paramEnv fd.params) fd.params fd.body = [] := by
    simp [body, assignedParts, orderedParts, scanBlock, scanStmt]
  rw [pars, body] at partsNil
  have penv : paramEnv ([] : List Param) = [] := rfl
  rw [penv] at partsNil
  simp only [elabFun]
  rw [tmp, body, pars, outResult_nil (by simp [FunDecl.resultOut, pars])]
  simp [resNone, elabBody_live, slotsOf, paramSlots, paramParts, paramEnv, declaredBlock, declared,
    dyingParams, ownedSlots, keptParts,
    managed, union, drops, diff, elabBlockLive, elabStmtLive_snd, elab_terminal_call _ _ _ _ named, partsNil, named,
    MojoGrimoire.Elab.Slots.partsIn, outerOnly, bareDecl]

/-- In the same declaration environment, the real body checker accepts the
output of the real function elaborator for any unused managed local initialized
from a nullary call. Only the original block is assumed to check. -/
theorem checkBlock_elabFun_single_call (p : Program) (fd : FunDecl) (s after : State) (x f : Name) (t : Ty)
    (named : x ≠ "_")
    (pars : fd.params = []) (body : fd.body = [.decl x t (some (.call f []))]) (managed : needsDrop t = true)
    (ok : (checkBlock p fd fd.body).run s = .ok ((), after)) (stage : after.phase ≠ .inst) :
    (checkBlock p fd (elabFun p fd).body).run s =
      .ok ((), {after with changes := [], vars := vacant x t [[]] :: after.vars.tail}) := by
  rw [elabFun_single_call p fd x f t named pars body managed]
  rw [body] at ok
  exact checkBlock_decl_drop p fd s after x t (.call f []) named ok stage

end MojoGrimoire.Check.SlotPreservation
