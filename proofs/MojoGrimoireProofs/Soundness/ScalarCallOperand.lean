import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.StructCallCheck
import MojoGrimoireProofs.Soundness.ListLenCheck
import MojoGrimoireProofs.Soundness.ScalarPrintOperand

/-!
Validating a call or a construction, in a program of the fragment,
wherever it appears: as a statement, as an operand or as a value. Every
step reads the state. Forwarded struct arguments may share a location.
The variables passed `mut` must reach distinct roots, and the call
records changes only to these roots. Success finds
the function that the call runs, or the struct it constructs, which no
variable hides, and types each argument at its parameter's or field's
type, and the call at the function's result type or the construction at
its struct; a call of `len` that no function of the program declares is
the standard library's `len`, of an `Int` or of a list variable, and of
the type `Int`; a call of `print` that declares no function and no struct
and that no variable hides is the standard library's `print`, of the type
`None`. The call gives no reference, so the check is the same however the
call's value is used.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- In a frame of scalars and lists, a successful check that rejects a
called variable finds no variable of the name `f`: neither an `Int`, a
`Bool` nor a list can be called. -/
theorem rejectCalledVar_unbound (prog : Program) {s : Check.State} (f : Name) (typing : CheckM Unit)
    (locals : ∀ v ∈ s.vars, v.name = f → (v.ty = .int ∨ v.ty = .bool) ∨ ∃ u, v.ty = .list u) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => s.vars.find? (·.name == f) = none) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun r => r = s.vars.find? (·.name == f))
  · exact CheckReads.bind (CheckReads.get s) fun _ same => CheckReads.pure _ (by rw [same])
  rintro _ rfl
  cases found : s.vars.find? (·.name == f) with
  | none => exact (CheckReads.rejectMisfit _ _ _).weaken fun _ _ => rfl
  | some v =>
    have name : v.name = f := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == f) found)
    rcases locals v (List.mem_of_find?_eq_some found) name with (ty | ty) | ⟨u, ty⟩ <;>
      simp only [Option.map_some, ty, lacks, hasMethod] <;> exact CheckReads.rejectAfter _ _

/-- A step that restores the state it started from, with any changes
recorded, reads it. -/
theorem setBack {α : Type} (x : CheckM α) (s : Check.State) (k : List Shape) :
    CheckReads (x >>= fun _ => set {s with changes := k}) s (fun _ => True) := by
  intro c b s' ok
  change (x {s with changes := c}).bind _ = _ at ok
  cases hx : x {s with changes := c} with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    rw [hx] at ok
    change Except.ok ((), {s with changes := k}) = _ at ok
    cases ok
    exact ⟨rfl, trivial⟩

/-- Typing the arguments of a call before its first, a place, restores
the state. -/
theorem typeFirstReads (prog : Program) (f : Name) (recv : CheckM Unit)
    (rest : List (Expr × CheckM Ty)) (s : Check.State) :
    CheckReads (typeFirst prog f recv rest) s (fun _ => True) := by
  unfold typeFirst
  apply CheckReads.bindGet
  intro c
  dsimp only
  have restore : CheckReads (set {s with changes := c} : CheckM PUnit) s (fun _ => True) :=
    fun _ _ _ ok => by
      cases ok
      exact ⟨rfl, trivial⟩
  split
  · exact setBack _ _ _
  · split
    · exact setBack _ _ _
    · exact restore

/-- Resolving the callee of a call reads the state. -/
theorem resolveCalleeReads (prog : Program) (f : Name) (recv : CheckM Unit) (s : Check.State) :
    CheckReads (resolveCallee prog f recv) s (fun _ => True) := by
  unfold resolveCallee
  apply CheckReads.bind (findVarReads f s)
  intro _ _
  split
  · apply CheckReads.bindGet
    intro _
    split
    · exact CheckReads.afterAny fun _ _ => CheckReads.fail _
    · exact CheckReads.pure _ trivial
  · exact CheckReads.pure _ trivial

/-- Requiring that the receiver of an in-place method may change reads
the state. -/
theorem requireInPlaceReads (f : Name) (args : List Expr) (s : Check.State) :
    CheckReads (requireInPlace f args) s (fun _ => True) := by
  unfold requireInPlace
  split
  · unfold requireMutable
    apply CheckReads.bind (lookupReads _ s)
    intro _ _
    split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.fail _
  · exact CheckReads.pure _ trivial

/-- In a program of the fragment that declares neither a struct nor a
function named `len`, validating the standard library's `len` of a scalar
argument, whose own checks read the state, reads the state. The argument
is read where it is when it is a place, and otherwise checked once it is
located.
Success types the call as `len` of an `Int`. -/
theorem lenOperand {prog : Program} {P : List (Name × Ty)} {s : Check.State} {e : Expr} {reading : CheckM Ty}
    (fragment : OpFunctions prog) (lenFree : structFree prog "len" = true)
    (builtin : findCallee prog "len" = none) (unbound : s.vars.find? (·.name == "len") = none)
    (h : opArg prog P e = true)
    (check : ∀ ref, CheckReads (checkExprAs prog ref e) s (ScalarTypedAs prog (Strict s) s.vars e))
    (place : ∀ p, e = .place p → reading = checkExprAs prog true e)
    (other : (∀ p, e ≠ .place p) → reading = do checkExprAs prog (← locOf prog e).isSome e) :
    CheckReads (lenCall prog [e] (typeArgs prog [e]) reading) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "len" [e])) := by
  have read : CheckReads reading s (ScalarTypedAs prog (Strict s) s.vars e) := by
    by_cases hp : ∃ p, e = .place p
    · obtain ⟨p, hp⟩ := hp
      rw [place p hp]
      exact check true
    · have notPlace : ∀ p, e ≠ .place p := fun p h => hp ⟨p, h⟩
      rw [other notPlace]
      exact CheckReads.bind ((ScalarCheck.scalarLocOfGet fragment h notPlace _).weaken
        fun _ _ => trivial) fun r _ => check _
  refine (lenCallReads h _ read).weaken ?_
  rintro _ ⟨rfl, u, typed, fits⟩
  rcases typed.valueOrStruct with (rfl | rfl | rfl) | ⟨S, rfl⟩
  · exact .len lenFree builtin unbound typed
  · cases fits
  · cases fits
  · cases fits

/-- In a program of the fragment that declares neither a struct nor a
function named `len`, validating the standard library's `len` of a scalar
argument, or of a list variable, reads the state. Success types the call
as `len` of an `Int` or of a list variable. -/
theorem lenAnyOperand {prog : Program} {s : Check.State} {e : Expr} {reading : CheckM Ty}
    {L R : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (lenFree : structFree prog "len" = true) (builtin : findCallee prog "len" = none)
    (unbound : s.vars.find? (·.name == "len") = none) (h : opArg prog P e = true)
    (avoid : opListUses prog L R (.call "len" [e]) = true)
    (check : opListUses prog L R e = true → ∀ ref,
      CheckReads (checkExprAs prog ref e) s (ScalarTypedAs prog (Strict s) s.vars e))
    (place : ∀ p, e = .place p → reading = checkExprAs prog true e)
    (other : (∀ p, e ≠ .place p) → reading = do checkExprAs prog (← locOf prog e).isSome e) :
    CheckReads (lenCall prog [e] (typeArgs prog [e]) reading) s
      (ScalarTypedAs prog (Strict s) s.vars (.call "len" [e])) := by
  by_cases ok : opListUses prog L R e = true
  · exact lenOperand fragment lenFree builtin unbound h (check ok) place other
  · obtain ⟨x, rfl⟩ : ∃ x, e = .place (.var x) := by
      rcases opListUses_call avoid with len | ⟨-, own⟩
      · simp only [opBuiltinLen, Bool.and_eq_true] at len
        match e, len.2 with
        | .place (.var x), _ => exact ⟨x, rfl⟩
      · exact absurd (own e (.head _)) ok
    have inL : x ∈ L := Classical.byContradiction fun out => ok (by simp [opListUses, out])
    rw [place _ rfl]
    cases found : s.vars.find? (·.name == x) with
    | none =>
      refine (lenCallReads (Q := fun _ => False) h _ fun c t s' ok => ?_).weaken
        fun _ ⟨_, _, never, _⟩ => never.elim
      rw [unknownVariable (s := {s with changes := c}) found] at ok
      contradiction
    | some v =>
      have mem := List.mem_of_find?_eq_some found
      have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      have notP : P.lookup x = none := by simpa [opArg, opExpr] using h
      obtain ⟨access, u, list, -⟩ := locals.list mem (name ▸ inL) (by rwa [name])
      exact lenListReads mode lenFree builtin unbound found access list

/-- Once a call selects an ordinary function, only its argument places
and the roots of references in scope matter. Other bindings need not be
initialized, including a receiver under construction. -/
theorem checkedNamedCall {prog : Program} {s : Check.State} {f : Name} {fd : FunDecl}
    {args : List Expr} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (locals : CallVars prog P s.vars args fd.params) (c : ScalarCallee prog f fd)
    (unbound : s.vars.find? (·.name == f) = none)
    (fields : opActuals prog P args (borrowParams prog f) = true) (uses : opNoElemMut prog f args = true)
    (checks : ∀ a ∈ args, opArg prog P a = true → ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (fit : Fit) (misfit : Check.State → Option CheckError) (asRef late : Bool) :
    CheckReads (do
      let locs ← locationArgs prog (funSig fd false).params args
      let ks ← Check.callOrder (ownArgs prog args) (misfit (← get)) locs
        (checkArgs prog fit f .call (funSig fd false).params args (funSig fd false).params.length args.length)
      finishCall prog asRef late f (funSig fd false) args ks) s
      (ScalarTypedAs prog (Strict s) s.vars (.call f args)) := by
  have result : ValueTy fd.result := by
    rcases fragment.result c.mem with h | h | h <;> simp [ValueTy, h]
  have sameParams := Check.funSig_params_noOut c.noOut
  obtain ⟨sameResult, origin⟩ := Check.funSig_of_noOut c.noOut false
  have sameOrigin := origin.trans c.origin
  refine (sigCallReads mode fragment _ (by rw [sameParams]; exact locals) sameOrigin
    (fun prm mem => (c.params prm (by rw [sameParams] at mem; exact mem)).elim ArgParam.scalar ArgParam.struct)
    (by rw [sameParams]; simpa [borrowParams, findStruct_free c.free, c.found] using fields) fit misfit asRef late
    (by rw [sameParams]; exact opNoElemMut_for uses c.found) checks).weaken ?_
  rintro _ ⟨rfl, arity, typed, places, exclusive, changeable⟩
  rw [sameParams] at arity typed places exclusive changeable
  rw [sameResult]
  exact .call c unbound result arity typed places exclusive changeable

/-- Checking a call or a construction in a program of the fragment, from
a frame of the fragment, with arguments whose own checks read the state
when they use the list variables only where the grammar allows them,
reads the state, however the call's value is used. Success finds the
function that the call runs, or the struct it constructs, which no
variable hides, one argument of its parameter's or field's type for each,
and types the call at the function's result type, or at the struct. -/
theorem checkedCallOperand {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    {L R : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (locals : LocalVars L R P s.vars) (h : opArg prog P (.call f args) = true)
    (avoid : opListUses prog L R (.call f args) = true)
    (argChecks : ∀ a ∈ args, opArg prog P a = true → opListUses prog L R a = true → ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.call f args) late target arg) s
      (ScalarTypedAs prog (Strict s) s.vars (.call f args)) := by
  obtain ⟨callee, fields, unnamed⟩ := opArg_call h
  have builtinFields (free : structFree prog f = true) (noneFound : findCallee prog f = none) : ∀ a ∈ args, opArg prog P a = true := by
    have noParams : borrowParams prog f = [] := by simp [borrowParams, findStruct_free free, noneFound]
    simpa [noParams, opActuals_nil, opArgs_eq_all, List.all_eq_true] using fields
  have notP : P.lookup f = none := by simpa using unnamed
  have callUses (named : f = "len" → (findCallee prog "len").isSome) :
      opNoElemMut prog f args = true ∧ ∀ a ∈ args, opListUses prog L R a = true := by
    rcases opListUses_call avoid with len | uses
    · simp only [opBuiltinLen, Bool.and_eq_true, beq_iff_eq] at len
      obtain ⟨⟨rfl, builtin⟩, -⟩ := len
      have known := named rfl
      rw [Option.isNone_iff_eq_none.mp builtin] at known
      cases known
    · exact uses
  rw [Check.checkExprAs_call]
  try dsimp only
  split
  all_goals (apply CheckReads.bind (resolveCalleeReads prog f _ s); intro _ _)
  all_goals (try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _))
  all_goals
    apply CheckReads.bind (requireInPlaceReads _ _ s)
    intro _ _
    apply CheckReads.bind (rejectCalledVar_unbound prog f _ (locals.unnamed notP))
    intro _ unbound
    split
    · rename_i sig hsig
      rcases callee with hf | cons
      · obtain ⟨fd, c, rfl⟩ := fragment.signature hf hsig
        have uses := callUses (fun e => by subst e; rw [c.found]; rfl)
        exact checkedNamedCall mode fragment locals.calls c unbound fields uses.1
          (fun a mem arg => argChecks a mem arg (uses.2 a mem)) _ _ asRef late
      · have uses := callUses (fun named => absurd named (constructs_len cons))
        have checks := fun a mem arg => argChecks a mem arg (uses.2 a mem)
        obtain ⟨sd, found, ⟨noInit, hs⟩ | ⟨fd, init, eligible, hs⟩⟩ := constructSig cons
        · rw [hs] at hsig
          cases hsig
          refine (sigCallReads mode fragment _ locals.calls rfl
            (fun prm mem => by
              obtain ⟨d, -, rfl⟩ := List.mem_map.mp mem
              exact ArgParam.owned rfl)
            (opActuals_of_args (by simpa [borrowParams, found, noInit, opActuals_nil] using fields) _)
            _ _ asRef late (NoMutableElement.owned (by
              intro prm mem
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
              rfl)) checks).weaken ?_
          rintro _ ⟨rfl, arity, typed, -⟩
          exact .construct found cons noInit unbound (by simpa using arity) (typed_fields typed)
        · rw [hs] at hsig
          cases hsig
          have each := (initializerEligible_parts eligible).2.2
          have params : borrowParams prog f = fd.params.tail := by simp [borrowParams, found, init]
          rw [params] at fields
          simp only [opArg, cons, ite_true, params, Bool.and_eq_true] at h
          refine (sigCallReads mode fragment _ locals.calls rfl
            (fun prm mem => (each prm mem).elim ArgParam.scalar ArgParam.struct)
            fields _ _ asRef late (noElementMut_for h.2) checks).weaken ?_
          rintro _ ⟨rfl, arity, typed, places, exclusive, changeable⟩
          exact .initializer found cons init eligible unbound arity typed places exclusive changeable
    · rename_i err hsig
      rcases callee with hf | cons
      · have fieldsAll := builtinFields hf (callSig_error hf hsig)
        have checks := fun a mem => argChecks a mem (fieldsAll a mem)
        split
        · first
            | (next e _ heq =>
                injection heq with h1 h2
                subst h1 h2
                exact lenAnyOperand mode fragment locals hf (callSig_error hf hsig) unbound (fieldsAll _ (.head _))
                  avoid
                  (checks _ (.head _)) (fun _ h => by cases h; simp [Check.checkExprAs_place, Check.usePlace_true])
                  fun h => absurd rfl (h _))
            | (next e _ _ =>
                apply lenAnyOperand mode fragment locals hf (callSig_error hf hsig) unbound (fieldsAll _ (.head _))
                  avoid
                  (checks _ (.head _))
                all_goals cases e <;> first
                  | (intro _ h; cases h <;> simp [Check.checkExprAs_place, Check.usePlace_true]; done)
                  | (intro h; exact absurd rfl (h _))
                  | (intros; rfl)
                  | (have := fieldsAll _ (.head _); simp [opArg, opExpr] at this))
        · simp only [Check.lenCall_eq]; exact CheckReads.rejectAfter _ _
        · exact printValueReads fragment hf (callSig_error hf hsig) h avoid unbound checks
        · exact CheckReads.rejectAfter _ _
        · exact CheckReads.rejectAfter _ _
        · exact CheckReads.rejectAfter _ _
        · exact CheckReads.fail _
      · obtain ⟨_, _, ⟨_, hs⟩ | ⟨_, _, _, hs⟩⟩ := constructSig cons <;>
          rw [hs] at hsig <;> cases hsig

end MojoGrimoire.Soundness
