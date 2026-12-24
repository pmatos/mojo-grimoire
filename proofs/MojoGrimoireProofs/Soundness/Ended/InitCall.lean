import MojoGrimoireProofs.Soundness.Ended.CallStep
import MojoGrimoireProofs.Soundness.Ended.InitStep

/-!
A new struct that an initializer makes, in both runs.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q prog : Program} [NoCopies q]

/-- The place in the arguments of what a call made, once the new struct comes before them. -/
def Made.later : Interp.Made → Interp.Made
  | .arg i => .arg (i + 1)
  | .hidden p => .hidden p

theorem madeBy_one (hid : CallTemps) (ps : List Pending) : madeBy 1 hid ps [] = (madeBy 0 hid ps []).map Made.later := by
  have one (l : List Place) (b : Bool) (j : Nat) : l.map Interp.Made.hidden ++ (if b then [Interp.Made.arg (j + 1)] else []) =
      (l.map Interp.Made.hidden ++ if b then [Interp.Made.arg (j + 0)] else []).map Made.later := by
    cases b <;> simp [Made.later, Function.comp_def]
  unfold madeBy
  simp only [one, List.map_append, List.map_flatMap]

/-- The end of the call of an initializer is that of a call with its other arguments. -/
theorem finishCall_self {destroy : Value → EvalM Unit} {drop : List Place → EvalM Unit} {early late : List Place} {hid : CallTemps} {ps : List Pending}
    {res : EvalM Value} (res' : EvalM Value) {r : Ref} {as : List Arg} :
    Interp.finishCall destroy drop early late false hid [] 1 ps res (.place r :: as) = Interp.finishCall destroy drop early late false hid [] 0 ps res' as := by
  have made : dropMade destroy (drop [·]) (.place r :: as) (madeBy 1 hid ps []) = dropMade destroy (drop [·]) as (madeBy 0 hid ps []) := by
    unfold dropMade
    rw [madeBy_one, ← List.map_reverse]
    generalize (madeBy 0 hid ps []).reverse = ms
    induction ms with
    | nil => rfl
    | cons m ms ih => rw [List.map_cons, forM_first, forM_first, ih]; cases m <;> rfl
  have turns (n : Nat) : turnsAfter n [] = [] := rfl
  have same (xs : List Arg) : inTurn [] xs = xs := rfl
  unfold Interp.finishCall
  simp only [turns, same, made, writeBacks, bind_pure_unit, Bool.false_eq_true, ite_false]

/-- What the construction of a struct with an initializer does. -/
theorem evalCall_init {c : Name} {args : List Expr} {sd : StructDecl} {fd : FunDecl} (hash : c.startsWith "#" = false)
    (found : findStruct prog c = some sd) (init : sd.init = some fd) (backs : backsIn prog env fd.params.tail args = false) (pre early post : List Place)
    (temps : tempsList args = [] ∨ post = []) (n : Nat) :
    ∃ (hid : CallTemps) (raised : List Pending → List Arg → EvalM Unit), NoTemps hid ∧ evalCall prog (n + 1) env (.call c args) pre early post false = nested 1 (do
      let v ← emptyStruct prog n sd
      let self ← alloc v
      let ps ← evalArgs prog n env fd.params.tail args [] ""
      let as ← loadArgs prog n env ps
      dropAll prog n env pre
      let _ ← callFun prog n (initReturns fd) (.place self :: as)
        (fun _ as => Interp.finishCall (destroy prog n) (dropAll prog n env) early [] false hid [] 1 ps (take self) as) (raised ps)
      let v ← take self
      dropAll prog n env post
      Pure.pure (.value v)) := by
  have struct : calleeStruct prog c = some sd := by unfold calleeStruct; simp only [hash, Bool.not_false, ite_true, found]
  have turns : (calleeTurns c).1 = [] := by unfold calleeTurns; simp only [hash, Bool.not_false, ite_true]
  have writes : Interp.writesBack prog env (.call c args) = false := by
    unfold Interp.writesBack
    simp only [struct, init, Option.any_some, backs]
  refine ⟨callTemps (.call c args) post, fun ps => finishRaised (destroy prog n) (fun ps => do
      dropAll prog n env (← ps.filterM (diesRaised env)))
    (.call c args) early ([] ++ post) (callTemps (.call c args) post) [] 1 ps, callTemps_none temps, ?_⟩
  have keep : post.filter (!((callTemps (.call c args) post).filled ++ (callTemps
      (.call c args) post).shown).flatten.contains ·) = post := by
    rw [(callTemps_none temps).flat]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  rw [evalCall]
  simp only [writes, keep, lateDrops, callEnds, struct, turns, constructWith, init, callTurned, turnsAfter, List.isEmpty_nil, ite_true,
    Bool.false_eq_true, ite_false, bind_assoc, pure_bind, Bool.false_and]

/-- The arguments of an initializer are evaluated for a callee with no name, which is no method. -/
theorem unnamed_method : calleeMethod "" = none := by
  have turns : "".startsWith "#" = false := by simp
  have name : calleeName "" = "" := by unfold calleeName calleeTurns; simp [turns]
  have split : "".splitOn "." = [""] := by
    rw [show "".splitOn "." = String.splitOnAux "" "." 0 0 0 [] from rfl, String.splitOnAux, ite_eq_left (show String.Pos.Raw.atEnd "" 0 = true by decide +kernel)]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, show String.Pos.Raw.extract "" 0 0 = "" by decide +kernel]
  unfold calleeMethod
  simp only [name, show "".startsWith "~" = false by simp, show "".contains '[' = false by simp, Bool.false_eq_true, ite_false, split]

/-- The construction of a struct with an initializer that the check accepts, in both runs. -/
theorem initCall {n : Nat} (good : Ended.program q = true) (oks : ∀ m ≤ n, ExprOk q m ∧ ResultOk q m ∧ OperandOk q m ∧ MadeOk q m) (I : InitOk q n)
    {c : Name} {sd : StructDecl} {fd : FunDecl} {p : Parts} {args : List Expr} {pre early post : List Place} (temps : tempsList args = [])
    (hash : c.startsWith "#" = false) (parts : structParts q c = some p) (plain : plainStruct q c = some sd) (init : sd.init = some fd)
    {h₁ h₂ h₃ h₄ : Held} {ls : List (Bool × Option Late)} {ms : List Name} (known : (Ended.params q fd.params.tail).isSome = true)
    (k₁ : arguments q h fd.params.tail args = some (h₁, ls, ms)) (k₂ : loads (ownLate ls) h₁ = some h₂) (k₃ : loads (otherLate ls) h₂ = some h₃)
    (k₄ : drops pre h₃ = some h₄) (muts : (ms.any (h₄.full · != some true) || !decide ms.Nodup) = false) (k₅ : drops (early ++ post) h₄ = some h')
    (g : Good s S) (sc : Scope s.store S.store h env) :
    Sim t T (evalCall q (n + 1) env (.call c args) pre early post false)
      (fun N => evalCall (stripProgram q) N env (.call c (stripExprs args)) [] [] [] false) s S (NewQ p h h' env s S) := by
  simp only [Bool.or_eq_false_iff] at muts
  have all : ∀ x ∈ ms, h₄.full x = some true := fun x hx => by simpa using List.any_eq_false.mp muts.1 x hx
  have nodup : ms.Nodup := by simpa using muts.2
  rw [drops_append] at k₅
  obtain ⟨h₅, k₅, k₆⟩ := Option.bind_eq_some_iff.mp k₅
  have name := plain_name plain
  have mem : sd ∈ q.structs := List.mem_of_find?_eq_some (plain_parts plain).1
  have fine : initializer q sd fd = true := by
    simp only [Ended.program, Bool.and_eq_true, List.all_eq_true] at good
    have := good.1.1.2 sd mem
    rwa [init] at this
  have solid : p.solid = true := by
    unfold initializer at fine
    rw [name, parts] at fine
    cases e : fd.params with
    | nil => rw [e] at fine; cases fine
    | cons self ps =>
      obtain ⟨g₀, params⟩ := Option.isSome_iff_exists.mp known
      rw [e, List.tail_cons] at params
      rw [e] at fine
      simp only [params, Bool.and_eq_true] at fine
      exact fine.1.1.1.1.1.1.2
  obtain ⟨g₀, params⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨v₀, is₀, fits₀, own₀, det₀⟩ := empty_parts parts plain solid
  have plain' := strip_plainStruct plain
  have : NoCopies (stripProgram q) := inferInstance
  have init' : (stripStruct sd).init = some (stripFun fd) := by simp [stripStruct, init]
  obtain ⟨hid, raised, no, e⟩ := evalCall_init (env := env) hash (plain_found plain) init (backs_none k₁ q env).1 pre early post (.inl temps) n
  obtain ⟨hid', right⟩ := Classical.skolem.mp fun N => evalCall_init (env := env) (args := stripExprs args) hash (plain_found plain') init'
    (backs_none k₁ (stripProgram q) env).2 [] [] [] (.inr rfl) N
  obtain ⟨raised', right⟩ := Classical.skolem.mp right
  refine Sim.succ ?_
  rw [e]
  simp only [fun N => (right N).2]
  refine Sim.level ?_
  refine Sim.bindLeft (own₀.own n) fun _ st ⟨e₁, e₂⟩ => ?_
  rw [e₁]
  cases (congrArg St.store e₂ : st = _)
  refine Sim.bindRight det₀.det ?_
  refine Sim.bindLeft (detAlloc _).own fun _ st ⟨e₁, e₂⟩ => ?_
  rw [e₁]
  cases (congrArg St.store e₂ : st = _)
  refine Sim.bindRight (detAlloc _).det ?_
  rw [← g.size]
  have other {v : Value} (is : isStruct v = true) : isStruct v = false → Plain v := fun no => by rw [is] at no; cases no
  have m₀ := push_moves g sc v₀ v₀
  have start := g
  have size := g.size
  have next : (s.store.push v₀).size = s.store.size + 1 := by simp
  refine (argsStep (f := "") unnamed_method args oks params k₁ (g.push (other is₀) (other is₀)) m₀.scope [] []).bind fun qs Qs s' S' g' ⟨qs', Qs', e, e', as, m⟩ => ?_
  simp only [List.reverse_nil, List.nil_append] at e e'
  subst e e'
  refine (simArgs g' m.scope as k₂ k₃ n).bind fun vs Vs s₁ S₁ g₁ ⟨e, given, ⟨ys, Ys⟩, e', f₁⟩ => ?_
  subst e e'
  refine Sim.bindLeft (ownDropAll f₁.scope k₄ n) fun _ st f₂ => ?_
  refine Sim.bindRight detDropNone ?_
  have m' := m.trans (f₁.trans f₂).moves
  have given := given.grown f₂.grown .refl
  simp only [next] at given
  refine Sim.bind (I (raised := raised qs) (raised' := fun N => raised' N Qs)
    (Q := fun v _ _ s'' S'' => isStruct v = true ∧ Fits p v ∧ Moves h h₅ env (s.store.push v) (S.store.push v) s''.store S''.store)
    fine (name ▸ parts) known given all nodup (f₂.good g₁ rfl rfl) sc g.size is₀ fits₀ m' fun v s'' S'' is fits g₂ m₂ given₂ => ?_)
    fun _ _ s'' S'' g ⟨v, is, fits, m₃⟩ => ?_
  · simp only [finishCall_self (Pure.pure Value.none)]
    exact (finishSim (s₀ := { s with store := s.store.push v }) (S₀ := { S with store := S.store.push v }) (by simp [g.size]) (push_moves g sc v v).scope g₂ m₂ k₅
      flat_none false false no (fun N => (right N).1) (by simpa using given₂) (ys.imp fun _ _ _ y => y.goes) (Ys.imp fun _ _ _ y => y.goes)).weaken
      fun _ _ s₁ S₁ _ m₁ => ⟨is, fits, m₁⟩
  · have whole : Whole q v := partsOf_whole parts fits
    have shown : isStruct v.blank = false → Plain v.blank := by
      cases v with
      | struct c fs => exact blank_struct
      | _ => cases is
    have cell : s''.store[s.store.size]? = some v := m₃.grown.lent push_get.2 is
    have cell' : S''.store[s.store.size]? = some v := m₃.grown'.lent (by rw [size]; exact push_get.2) is
    simp only [take, lift_bind, lift_pure, bind_assoc, pure_bind]
    refine Sim.bindLeft (Has.readWhole (r := ⟨s.store.size, []⟩) ⟨v, cell, rfl⟩ whole.facts.1 true).own fun _ st ⟨e₁, e₂⟩ => ?_
    rw [e₁]
    cases (congrArg St.store e₂ : st = _)
    refine Sim.bindRight (Has.readWhole (r := ⟨s.store.size, []⟩) ⟨v, cell', rfl⟩ whole.facts.1 true).det ?_
    have m₄ := m₃.put sc size v.blank
    refine Sim.bindLeft (sureWrite (r := ⟨s.store.size, []⟩) (u := v.blank) cell rfl).own fun _ st ⟨_, e₂⟩ => ?_
    have e₂ : st = s''.store.set! s.store.size v.blank := congrArg St.store e₂
    subst e₂
    refine Sim.bindRight (sureWrite (r := ⟨s.store.size, []⟩) (u := v.blank) cell' rfl).det ?_
    have a := stored_set (v := v.blank) cell
    have a' := stored_set (v := v.blank) cell'
    have g : Good { s'' with store := s''.store.set! s.store.size v.blank } { S'' with store := S''.store.set! s.store.size v.blank } :=
      ⟨g.output, g.system, a.size.trans (g.size.trans a'.size.symm), a.plain shown g.left, a'.plain shown g.right⟩
    refine Sim.bindLeft (ownDropAll (s := { s'' with store := s''.store.set! s.store.size v.blank })
      (S := { S'' with store := S''.store.set! s.store.size v.blank }) m₄.scope k₆ n) fun _ st f₃ => ?_
    refine Sim.bindRight detDropNone ?_
    exact .pure (f₃.good g rfl rfl) ⟨v, rfl, rfl, is, fits, ((push_moves start sc v.blank v.blank).trans m₄).trans f₃.moves⟩

end MojoGrimoire.Soundness.Ended
