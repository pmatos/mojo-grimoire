import MojoGrimoireTest.Soundness.ListCallOutcome
import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.ListChecked
import MojoGrimoireProofs.Soundness.ScalarParamState
import MojoGrimoireProofs.Soundness.ScalarCleanup

/-! Binding the same list twice, including an empty list. -/

namespace MojoGrimoireTest.Soundness.ListBinding
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def pair (u : Ty) : FunDecl :=
  ⟨"pair", [⟨.read, "a", .list u⟩, ⟨.read, "b", .list u⟩], .noneType, [], none⟩

/-- Two read-only parameters can borrow the same list from the caller.
The callee starts with a valid frame and neither parameter is owned. -/
example (prog : Program) (safe : NoDeinit prog) (fuel : Nat) (m : Machine)
    (u : Ty) (es : List Value) (loc : Nat) (slot : m.store[loc]? = some (.list es))
    (typed : LocalValue (.list u) (.list es)) :
    Executes (bindParams prog fuel (pair u).params [.place ⟨loc, []⟩, .place ⟨loc, []⟩]) m
      (fun env store => ScalarFrame prog store (funStart prog (pair u) .flow).vars env ∧
        Borrowed prog env store ∧ store[loc]? = some (.list es)) := by
  let outer : Env := [("xs", ⟨⟨loc, []⟩, true, .list u, false, none⟩)]
  have arg (x : Name) : ArgAt prog outer m.store ⟨.read, x, .list u⟩ (.place ⟨loc, []⟩) :=
    .inr (.inr ⟨rfl, rfl, ⟨_, .head _, rfl, rfl⟩, u, rfl, es, slot, typed⟩)
  have noOut : ∀ p ∈ (pair u).params, p.conv ≠ .out := by simp [pair]
  refine (bindParams_scalar (parts := false) (outer := outer) fuel m noOut rfl ?_ (by simp [pair, PlacesApart])
    (by simp [tempLocs]) (by simp [tempLocs])).weaken ?_
  · intro p a mem
    simp [pair] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact arg _
  · rintro env store ⟨cells, grown, -⟩
    have frame := cells.frameOf (fd := pair u) .flow (by simp [pair]) (by simp [pair]) (by simp [pair]) safe
    exact ⟨frame, frame.cleanupBindings.borrowed, grown.list slot⟩

/-- The caller's declared element type matters even when there are no elements. -/
example (prog : Program) :
    ¬ ArgAt prog [("xs", ⟨⟨0, []⟩, true, .list .bool, false, none⟩)] #[.list []]
      ⟨.read, "a", .list .int⟩ (.place ⟨0, []⟩) := by
  simp [ArgAt, StructBorrow]

/-- Passing a list onward from a read-only parameter needs no fresh cell. -/
example {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {v : VarState}
    (frame : ScalarFrame prog m.store vars env) (found : vars.find? (·.name == "a") = some v)
    (read : v.access = .readOnly) (ty : v.ty = .list .bool) (init : initialized v.uninit [] = true)
    (fuel : Nat) :
    ∃ loc, ArgAt prog env m.store ⟨.read, "b", .list .bool⟩ (.place ⟨loc, []⟩) ∧
      ReadOnly (prepareArg prog (placeRef prog fuel env) (evalOperand prog fuel env)
        (evalResult prog fuel env ·) (evalResult prog fuel env ·) ⟨.read, "b", .list .bool⟩
        (.place (.var "a"))) m (.arg (.place ⟨loc, []⟩)) :=
  prepareArg_readList frame found (.inr (.inl read)) ty (.inr rfl) init fuel _ _ _ _

/-- The actual binding retains the same root for both names and allocates
no temporary, including when the argument is an empty list. -/
example (prog : Program) (u : Ty) (es : List Value) (n : Nat) :
    let m : Machine := (atStore #[.list es])
    let r : Ref := ⟨0, []⟩
    let b : Binding := ⟨r, false, .list u, false, none⟩
    (bindParams prog n (pair u).params [.place r, .place r]).run m =
      (.ok [("a", b), ("b", b)], m) := rfl

-- Reachable flow requires initialization. The same check in the type
-- phase gives no such guarantee.
private def blank : MojoGrimoire.Check.State :=
  { vars := [SlotPreservation.vacant "ys" (.list .int) []], live := true,
    stale := [], changes := [], resolved := [] }

private def passing := checkArg (⟨[], [], []⟩ : Program) .call "f"
  ⟨.read, "xs", .list .int⟩ .call (.place (.var "ys"))

#guard (passing.run blank) matches .error (.uninitializedUse (.var "ys"))
#guard (passing.run {blank with phase := .type}) matches .ok _
#guard (passing.run {blank with live := false}) matches .ok _
#guard (passing.run {blank with vars := [paramState ⟨.read, "ys", .list .bool⟩]}) matches
  .error (.typeMismatch (.list .int) (.list .bool))
private def caller : MojoGrimoire.Check.State :=
  { vars := [paramState ⟨.read, "xs", .list .int⟩], live := true, stale := [], changes := [], resolved := [] }

/-- A real call check on a read-only parameter supplies both arguments.
The amount of fuel for binding may differ from that for evaluation. -/
example {prog : Program} {env : Env} {m : Machine}
    (callee : callSig prog "len" = .ok ⟨none, (pair .int).params, .int, none, false⟩)
    (ok : (checkExprAs prog false (.call "len" reads)).run caller = .ok (.int, caller))
    (frame : ScalarFrame prog m.store caller.vars env) (n k : Nat) :
    Executes (do
      let pending ← evalArgs prog n env (pair .int).params reads
      let actual ← loadArgs prog n env pending
      bindParams prog k (pair .int).params actual) m
      (fun inner store => ParamCells prog (pair .int).params store inner) := by
  have locals : LocalVars ["xs"] [] [] caller.vars := by
    simp [LocalVars, caller, paramState, ScalarAccess]
  exact bindCheckedListReads ⟨.inl rfl, rfl⟩ ⟨rfl, rfl⟩ locals callee ok frame n k
    (by simp [reads]) (by simp [pair])

-- Matching both arguments succeeds before the call checks exclusivity.
#guard ((checkArgs ⟨[], [], []⟩ .call "f" .call mixed reads 2 2).run
  {caller with vars := [paramState ⟨.mutable, "xs", .list .int⟩]}) matches .ok _

/-- A successful call excludes the repeated argument. -/
example {p : Program} {sig : Signature} {s out : MojoGrimoire.Check.State} {t : Ty}
    (mode : ScalarMode s) (locals : LocalVars ["xs"] [] [] s.vars)
    (callee : callSig p "f" = .ok sig)
    (ps : sig.params = mixed) :
    (checkExprAs p false (.call "f" reads)).run s ≠ .ok (t, out) := by
  intro ok
  have apart := (checkedListCall mode locals callee ok (by simp [reads]) (by simp [ps, mixed])).2.2.2
  simp [ps, mixed, reads] at apart

/-- Passing a mutable list and a read-only list to different parameters
preserves the caller's store until entry to the body. -/
example {p : Program} {s out : MojoGrimoire.Check.State} {t : Ty} {env : Env} {m : Machine}
    (mode : ScalarMode s) (strict : Strict s) (locals : LocalVars ["dst", "src"] [] [] s.vars)
    (callee : callSig p "f" = .ok ⟨none, mixed, .noneType, none, false⟩)
    (ok : (checkExprAs p false (.call "f" distinct)).run s = .ok (t, out))
    (frame : ScalarFrame p m.store s.vars env) (n k : Nat) :
    Executes (do
      let pending ← evalArgs p n env mixed distinct
      let actual ← loadArgs p n env pending
      bindParams p k mixed actual) m
      (fun inner store => store = m.store ∧ ParamCells p mixed store inner) :=
  bindCheckedListBorrows mode strict locals callee ok frame n k (by simp [distinct]) (by simp [mixed])

end MojoGrimoireTest.Soundness.ListBinding
