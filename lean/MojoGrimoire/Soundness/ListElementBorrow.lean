import MojoGrimoire.Check.ListPassing
import MojoGrimoire.Soundness.ListElementWrite
import MojoGrimoire.Soundness.ListIndexCheck
import MojoGrimoire.Soundness.ScalarMutCheck
import MojoGrimoire.Soundness.StructArgument
import MojoGrimoire.Soundness.ScalarEval

/-!
The mutable element case for the mixed argument induction of #36 step 4.
The single argument check supplies its typing and permission to change
the list. Exclusivity comes from the enclosing call. Preparation includes
the temporary step of `argsOrder`: even an integer element of a list
stays at its path, unlike an element of an integer (#36 step 8).
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A direct list variable whose element can be lent to a mutable
parameter. Initialization is required only in reachable flow. -/
inductive CheckedListElement (prog : Program) (s : Check.State) (x : Name) (i : Expr) (u : Ty) : Prop where
  | element {v : VarState} (found : s.vars.find? (·.name == x) = some v)
      (access : ScalarAccess v.access) (ty : v.ty = .list u) (scalar : u = .int ∨ u = .bool)
      (change : v.access.canChange = true) (init : Strict s → initialized v.uninit [] = true)
      (index : ScalarTypedAs prog (Strict s) s.vars i .int)

/-- The check of a mutable argument matches the element's type to the
parameter, requires a writable list and records the indexed place. -/
theorem checkListElementArgument {prog : Program} {s : Check.State} {L R : List Name} {P : List (Name × Ty)}
    {x : Name} {i : Expr} (mode : ScalarMode s) (locals : LocalVars L R P s.vars)
    (inL : x ∈ L) (notP : P.lookup x = none)
    (list : ∀ t es, i ≠ .list t es) (str : ∀ a, i ≠ .str a)
    (index : ∀ ref, CheckReads (checkExprAs prog ref i) s (ScalarTypedAs prog (Strict s) s.vars i))
    (fit : Fit) (f name : Name) (load : ArgLoad) (u : Ty) :
    CheckReads (checkArg prog fit f ⟨.mutable, name, u⟩ load (.place (.index (.var x) i))) s
      (fun l => CheckedListElement prog s x i u ∧ l.1 = [.index (.var x) i]) := by
  rw [checkArg_place]
  cases found : s.vars.find? (·.name == x) with
  | none =>
    intro changes _ _ ok
    obtain ⟨_, _, indices, -⟩ := CallInput.bind_success ok
    exact False.elim (checkIndices_missing (s := {s with changes := changes}) found indices)
  | some v =>
    have key : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, t, ty, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (key ▸ inL) (by rwa [key])
    apply CheckReads.bind (elemIndicesReads mode found ty list str index)
    intro _ typed
    have noConv : fnConverts t u = false := by
      rcases scalar with rfl | rfl <;> cases u <;> rfl
    have read := elemPlaceReads (prog := prog) i found access ty
    have writable := ScalarCheck.requireMutableReads (.index (.var x) i) fit s
    apply CheckReads.bind (ScalarCheck.intElemBoolReads prog _ s)
    intro temp _
    cases temp <;> simp only [passPlace_mutable, passIntElem_eq, bind_assoc,
      Bool.false_eq_true, ite_false, ite_true, BEq.rfl]
    all_goals
      apply CheckReads.bind read
      rintro _ ⟨rfl, init⟩
    case' false =>
      apply CheckReads.bind writable
      intro _ change
      apply CheckReads.bind (ScalarCheck.expectSame fit _ _ noConv)
      rintro _ rfl
    case' true =>
      apply CheckReads.bind (ScalarCheck.expectSame fit _ _ noConv)
      rintro _ rfl
      apply CheckReads.bind writable
      intro _ change
    all_goals
      exact CheckReads.bind (ScalarCheck.markReads s) fun _ _ =>
        CheckReads.pure _ ⟨.element found access ty scalar (change v found) init typed, rfl⟩

/-- In a successful call, every other direct list borrow, before or
after this argument, must use a different variable. -/
theorem CheckedListElement.apart {prog : Program} {s out : Check.State} {x name f : Name}
    {i : Expr} {u t : Ty} {sig : Signature} {args : List Expr}
    {asRef late arg : Bool} {target : Option Place} {before after : List (Expr × Param)}
    (checked : CheckedListElement prog s x i u) (callee : callSig prog f = .ok sig)
    (ok : (checkExprAs prog asRef (.call f args) late target arg).run s = .ok (t, out))
    (split : args.zip sig.params = before ++ (.place (.index (.var x) i), ⟨.mutable, name, u⟩) :: after) :
    ∀ a ∈ before ++ after, ¬ ListBorrow s.vars x a := by
  cases checked with
  | element found access ty _ _ _ _ =>
    have exclusive := checkExprAs_listArgumentsApart callee ok
    rw [split, List.pairwise_append, List.pairwise_cons] at exclusive
    intro a mem other
    rcases List.mem_append.mp mem with left | right
    · cases (exclusive.2.2 a left _ (.head _) x other (.element found ty access.notAlias)).2
    · cases (exclusive.2.1.1 a right x (.element found ty access.notAlias) other).1

/-- Preparation in reachable flow retains the caller's root and the
selected element's type, together with the effects of the index. -/
theorem prepareArg_listElement {prog : Program} {s : Check.State} {env : Env} {m : Machine}
    {x : Name} {i : Expr} {u : Ty} {building : Bool} {fuel : Nat}
    (checked : CheckedListElement prog s x i u) (strict : Strict s)
    (frame : ScalarFrame prog m.store s.vars env building) (calls : SafeCalls prog fuel)
    (name : Name) (operand : Expr → EvalM Operand) (result copyResult : Expr → EvalM Result) :
    let a := Expr.place (.index (.var x) i)
    let prm : Param := ⟨.mutable, name, u⟩
    RunsAs (do
      let p ← prepareArg prog (placeRef prog fuel env) operand result copyResult prm a
      intElemArg prog env prm a p) m (fun p after =>
        Overwrites env m.store after.store ∧ ∃ v loc j w,
          s.vars.find? (·.name == x) = some v ∧ v.access.canChange = true ∧
          env.lookup x = some (varBinding loc v) ∧ p = .arg (.place ⟨loc, [.elem j]⟩) ∧
          partAt after.store ⟨loc, [.elem j]⟩ = some w ∧ ScalarValue u w) := by
  cases checked with
  | element found access ty _ change init index =>
    obtain ⟨loc, es, lookup, slot, typed⟩ := frame.lookupList found access ty (init strict)
    have locate := elemRefAt (prog := prog) (i := i) lookup rfl slot fuel fun n lt =>
      (evalScalarTyped (index.strict strict) (.inl rfl) n m (calls.mono (Nat.le_of_lt lt)) frame).value
    dsimp only
    simp only [prepareArg, passedByValue_mutable prog (prm := ⟨.mutable, name, u⟩) rfl,
      Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
    refine locate.runs.bind ?_
    rintro r after ⟨⟨j, inBounds, rfl⟩, grown⟩
    rw [intElemArg_eq_pure prog env _ _ _ (by
      rintro q h
      cases h
      simp [intElemAt, Interp.placeTy, lookup, varBinding, ty])]
    exact RunsAs.pure ⟨grown, _, loc, j, es[j], found, change, lookup, rfl,
      by simp [partAt, grown.list slot, Value.get, inBounds], typed _ (List.getElem_mem inBounds)⟩

end MojoGrimoire.Soundness
