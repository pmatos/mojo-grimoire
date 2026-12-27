import MojoGrimoireProofs.Soundness.InitializerRead
import MojoGrimoireProofs.Soundness.ScalarCheckExpr

/-!
Scalar expressions during construction. A field in an argument,
including an operand of a nested call, needs to be initialized exactly
as a field read directly in an assignment. A mutable argument can name
an ordinary parameter but cannot be a field of the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State}
  {v : VarState} {e : Expr}

/-- Scalar expressions built from ordinary variables and scalar fields of
the receiver and borrowed parameters. A call may also forward a borrow. -/
inductive InitializerExpr (prog : Program) (name : Name) (ps : List Param) : Expr → Prop where
  | int (n : Int) : InitializerExpr prog name ps (.int n)
  | bool (b : Bool) : InitializerExpr prog name ps (.bool b)
  | var {x} (other : (initializerPlaces prog name ps).lookup x = none) :
      InitializerExpr prog name ps (.place (.var x))
  | field {p} (read : fieldRead prog (initializerPlaces prog name ps) p = true) :
      InitializerExpr prog name ps (.place p)
  | unary {op a} (plain : noCast op = true) (arg : InitializerExpr prog name ps a) : InitializerExpr prog name ps (.unary op a)
  | binary {op a b} (left : InitializerExpr prog name ps a) (right : InitializerExpr prog name ps b) :
      InitializerExpr prog name ps (.binary op a b)
  | call {f fd args} (other : (initializerPlaces prog name ps).lookup f = none)
      (named : OrdinaryCallee f) (free : structFree prog f = true) (found : findCallee prog f = some fd)
      (fields : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g))
      (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
      (forwards : initializerForward prog name ps args fd.params = true) :
      InitializerExpr prog name ps (.call f args)

/-- A forwarded struct is never an ordinary scalar argument. -/
theorem initializerBorrow_false (arg : opArg prog (initializerPlaces prog name ps) e = true) :
    initializerBorrow prog name ps e = false := by
  cases h : initializerBorrow prog name ps e with
  | false => rfl
  | true =>
    simp only [initializerBorrow, Bool.and_eq_true] at h
    obtain ⟨p, x, t, S, rfl, root, named, typed⟩ := forwardPlace_parts h.1
    cases p with
    | var y =>
      cases Option.some.inj root
      simp [opArg, opExpr, named] at arg
    | field q f => simp [opArg, opExpr, fieldRead, root, named, typed] at arg
    | _ => cases root

/-- Argument positions that carry borrows must name struct parameters
of the callee. All other arguments are scalar expressions. -/
theorem opActuals_of_initializer {args : List Expr} {params : List Param}
    (forwards : initializerForward prog name ps args params = true)
    (each : ∀ a ∈ args, initializerBorrow prog name ps a = false →
      opExpr prog (initializerPlaces prog name ps) a = true) :
    opActuals prog (initializerPlaces prog name ps) args params = true := by
  induction args generalizing params with
  | nil => simp [opActuals]
  | cons a rest ih =>
    simp only [initializerForward, Bool.and_eq_true] at forwards
    rw [opActuals, Bool.and_eq_true]
    refine ⟨?_, ih forwards.2 (fun b mem => each b (List.mem_cons_of_mem _ mem))⟩
    cases borrowed : initializerBorrow prog name ps a with
    | false => simp [opArg_of_expr (each a (.head _) borrowed)]
    | true =>
      have target := forwards.1
      simp [borrowed] at target
      simp only [initializerBorrow, Bool.and_eq_true] at borrowed
      simp [target, borrowed.1]

theorem InitializerExpr.operand (h : InitializerExpr prog name ps e) :
    opExpr prog (initializerPlaces prog name ps) e = true := by
  induction h with
  | int | bool => simp [opExpr]
  | var other => simp [opExpr, other]
  | @field p read => cases p <;> first | simpa [opExpr] using read | simp [fieldRead] at read
  | unary plain _ ih => simpa [opExpr, plain] using ih
  | binary _ _ l r => simp [opExpr, l, r]
  | @call f fd args other named free found _ _ forwards ih =>
    have params : borrowParams prog f = fd.params := by simp [borrowParams, findStruct_free named free, found]
    simp [opExpr, opFree, other, free, named.named, found, params, opActuals_of_initializer forwards ih]

theorem initializerArg_noIndex
    (expr : initializerBorrow prog name ps e = false → InitializerExpr prog name ps e)
    (p : Place) (i : Expr) : e ≠ .place (.index p i) := by
  intro eq
  subst e
  cases expr rfl with
  | field read => cases read

/-- A root other than the receiver in the table of struct places
belongs to a borrowed parameter. -/
theorem ReceiverFrame.readOnlyRoot (frame : ReceiverFrame name ps s v) {p : Place} {x : Name}
    (root : placeRoot p = some x) (other : x ≠ "self") :
    ReadOnlyRoot (initializerPlaces prog name ps) s.vars (.place p) := by
  rintro q y t w eq hq named found
  cases eq
  cases Option.some.inj (root.symm.trans hq)
  obtain ⟨pre, post, split, _⟩ := List.lookup_eq_some_iff.mp named
  have mem : (x, t) ∈ initializerPlaces prog name ps := by simp [split]
  simp only [initializerPlaces, List.mem_cons, Prod.mk.injEq, other, false_and, false_or,
    List.mem_map, List.mem_filter] at mem
  obtain ⟨prm, ⟨hp, struct⟩, rfl, rfl⟩ := mem
  cases Option.some.inj ((frame.param hp).symm.trans found)
  rw [Check.paramState_ty]
  exact ⟨rfl, (paramState_struct struct).2.2.1, structParam_ty struct⟩

/-- The table of struct places gives the receiver and each borrowed parameter its type. -/
theorem ReceiverFrame.placeTypes (frame : ReceiverFrame name ps s v) (x : Name) (t : Ty) (w : VarState)
    (named : (initializerPlaces prog name ps).lookup x = some t) (found : s.vars.find? (·.name == x) = some w) :
    w.ty = t := by
  by_cases self : x = "self"
  · subst self
    rw [frame.found] at found
    cases found
    simpa [initializerPlaces, frame.typed] using named
  · exact (frame.readOnlyRoot (prog := prog) (p := .var x) rfl self (.var x) x t w rfl rfl named found).1

theorem ReceiverFrame.callVars (frame : ReceiverFrame name ps s v) {args : List Expr} {params : List Param}
    (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
    (fields : ∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g)) :
    CallVars prog (initializerPlaces prog name ps) s.vars args params := by
  refine ⟨fun w mem => .inl (frame.noAlias w mem), frame.origins, ?_, frame.placeTypes⟩
  intro a prm mem
  cases borrowed : initializerBorrow prog name ps a with
  | false => exact .inr ⟨opArg_of_expr (each a (List.of_mem_zip mem).1 borrowed).operand, fields a prm mem⟩
  | true =>
    simp only [initializerBorrow, Bool.and_eq_true] at borrowed
    obtain ⟨p, x, _, _, rfl, root, _⟩ := forwardPlace_parts borrowed.1
    exact .inl (frame.readOnlyRoot root (by simpa [root] using borrowed.2))

/-- Where the checker keeps the slots of borrowed values does not matter
to the frame. -/
theorem ReceiverFrame.booked (frame : ReceiverFrame name ps s v) (k : Booking) :
    ReceiverFrame name ps (Soundness.booked s k) v :=
  ⟨frame.vars, frame.named, frame.typed, frame.out, frame.flow, frame.ending, frame.unique, frame.quiet, frame.views, frame.bare, frame.still⟩

/-- The remaining bindings are scalar parameters. -/
theorem ReceiverFrame.scalar (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∨ structParam prog p = true)
    {w : VarState} (mem : w ∈ s.vars) (other : (initializerPlaces prog name ps).lookup w.name = none) :
    ScalarAccess w.access ∧ (w.ty = .int ∨ w.ty = .bool) := by
  have absent := List.lookup_eq_none_iff.mp other
  have ne : w.name ≠ "self" := by simpa using absent ("self", .struct name) (.head _)
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mem.resolve_right (fun eq => ne (eq ▸ frame.named)))
  have param := List.mem_reverse.mp hp
  have scalar := (ordinary p param).resolve_right (fun struct => by
    have mem : (p.name, p.ty) ∈ initializerPlaces prog name ps :=
      .tail _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨param, struct⟩, rfl⟩)
    simpa [Check.paramState_name] using absent _ mem)
  exact ⟨(paramState_scalar scalar).2.2.1, by rw [Check.paramState_ty]; exact (scalarParam_parts scalar).2⟩

/-- A successful check derives the ordinary scalar typing, including
the result and argument types, exclusivity and mutability of every call.
It leaves the receiver and ordinary parameters in place. -/
theorem InitializerExpr.checked (h : InitializerExpr prog name ps e) (fragment : OpFunctions prog)
    (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  induction h generalizing s asRef with
  | int i => rw [Check.checkExprAs_int]; exact CheckReads.pure _ (.int i)
  | bool b => rw [Check.checkExprAs_bool]; exact CheckReads.pure _ (.bool b)
  | @var x other =>
    intro c t next ok
    cases found : s.vars.find? (·.name == x) with
    | none => rw [unknownVariable (s := {s with changes := c}) found] at ok; contradiction
    | some w =>
      have named : w.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨access, scalar⟩ := frame.scalar (fun p mem => (ordinary p mem).1) (List.mem_of_find?_eq_some found) (by rwa [named])
      obtain ⟨rfl, rfl, init⟩ :=
        checkedVariableAs (s := {s with changes := c}) (frame.mode.changes c) found access scalar ok
      exact ⟨rfl, .var found access scalar init⟩
  | @field p read =>
    obtain ⟨x, t, u, steps, inP, path, typed, scalar, notVar⟩ := fieldRead_parts read
    by_cases named : x = "self"
    case neg =>
      exact fieldUse (Strict s) (frame.readOnlyRoot (placeRoot_of_fieldSteps path) named).readable
        read asRef false none false
    subst x
    have ty : t = .struct name := by simpa [initializerPlaces, List.lookup] using inP.symm
    subst t
    have place : ReceiverField prog name p u :=
      ⟨by rwa [← fieldSteps_path path], notVar, typed⟩
    apply (frame.read place scalar asRef).weaken
    rintro _ ⟨rfl, filled⟩
    exact .field frame.found (placeRoot_of_fieldSteps path) ⟨.inr ⟨frame.out, filled⟩, name, frame.typed⟩
      notVar (by rw [frame.typed]; exact typed) scalar
  | unary plain arg ih =>
    exact scalarUnaryReads asRef plain arg.operand
      (ih (frame.booked ⟨false, s.slotFrom, s.standing, s.owed⟩) _)
  | binary left right ihl ihr =>
    have noTemps : s.vars.any (isTempName ·.name) = false := by
      rw [List.any_eq_false]
      intro w mem
      rw [frame.vars, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
        rw [Check.paramState_name]
        simp [(ordinary p (List.mem_reverse.mp hp)).2]
      · rw [frame.named, isTempName, String.startsWith_string_iff]
        decide
    exact scalarBinaryReads asRef fragment noTemps left.operand right.operand
      (fun k ref => ihl (frame.booked k) ref) (fun k ref => ihr (frame.booked k) ref)
  | @call f fd args other named free found fields each forwards ih =>
    have callee := fragment.callee named free found
    have names : ∀ w ∈ s.vars, w.name = f → (w.ty = .int ∨ w.ty = .bool) ∨ ∃ u, w.ty = .list u :=
      fun w mem eq => .inl (frame.scalar (fun p mem => (ordinary p mem).1) mem (by rwa [eq])).2
    have sig := callSig_of_found callee.ordinary callee.free callee.found
    have h := InitializerExpr.call other named free found fields each forwards
    have actuals := (opArg_call (opArg_of_expr h.operand)).2.1
    rw [Check.checkExprAs_plainCall prog asRef args false none false named (fragment.2.2.2.refs f)]
    dsimp only
    split
    all_goals (apply CheckReads.bind (resolveCalleeReads prog f _ s); intro _ _)
    all_goals (try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _))
    all_goals
      apply CheckReads.bind (requireInPlaceReads _ _ s)
      intro _ _
      apply CheckReads.bind (rejectCalledVar_unbound prog f _ names)
      intro _ unbound
      rw [sig]
      dsimp only
      refine CheckReads.bind (checkOptionsReads prog f _ s) fun _ _ => ?_
      rw [callee.settled fragment, pure_bind]
      exact checkedNamedCall frame.mode fragment (frame.callVars each fields) callee unbound actuals
        (opNoElemMut_noElem fun a mem => initializerArg_noIndex (each a mem))
        (fun a mem arg k ref => ih a mem (initializerBorrow_false arg) (frame.booked k) ref)
        (fun a mem _ q i eq => absurd eq (initializerArg_noIndex (each a mem) q i)) _ (callFit_noIndex _ _) _ _ asRef false

end MojoGrimoire.Soundness
