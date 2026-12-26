import MojoGrimoireProofs.Soundness.Ended.ListRuns
import MojoGrimoireProofs.Soundness.Ended.CallShape
import MojoGrimoireProofs.Check.CalleeNames

/-!
The steps of a call of `append` or `pop`, and of `len`.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {env : Env} {prog : Program}

theorem methodTemps_none {p : Place} {m : Name} {args : List Expr} {post : List Place} (none : tempsList args = [] ∨ post = []) :
    NoTemps (callTemps (.method p m args) post) := callTemps_none (f := "") none

/-- What a method of a list reads of an argument whose operand is `o`. -/
def argSide (load : Operand → EvalM Value) (getter : GetterCall) (o : Operand) : EvalM (Side × Option Value) := do
  match ← loadResult load getter o with
  | .ref r => do Pure.pure ((none, ← ownMemory (← readRef r)), none)
  | .value v => Pure.pure ((none, v), none)

/-- What a call of `append` or `pop` does with the list at `r`. -/
def listChange (prog : Program) (n : Nat) (env : Env) (ty : Ty) (r : Ref) (m : Name) (args : List Expr) (before : EvalM Unit)
    (finish : EvalM Value → EvalM Unit) : EvalM Result := do
  let ss ← loadFirst (fun o : Expr × Operand => listArgRank m o.1 o.2) (fun o => argSide (loadOperand prog n env) (loadGetter prog n env) o.2)
    (← args.mapM fun e => do Pure.pure (e, ← listOperand (evalOperand prog n env) false e))
  before
  let res ← dropOnRaise (destroy prog n) (Thunk.mk fun _ => ss.filterMap (·.2)) (listMethodRun
    (elementsEqual prog (callFun prog n · · (fun _ _ => Pure.pure ()) fun _ => Pure.pure ()) (n + 1)) (destroy prog n) ownMemory (n + 1) (Interp.seqElem ty) r m
    ((ss.map (·.1)).map (·.2)) (ss.map (·.1)))
  finish (Pure.pure res.owned)
  (ss.filterMap (·.2)).forM (destroy prog n)
  Pure.pure res

/-- `methodCallWith` once it has the value of the receiver, for a method that is none of the built-in ones. -/
def onReceiver (prog : Program) (env : Env) (fuel : Nat) (ev : Evaluators)
    (ends : (Nat → List Pending → EvalM Value → List Arg → EvalM Unit) × (Nat → List Pending → List Arg → EvalM Unit)) (dropPre : EvalM Unit)
    (p : Place) (m : Name) (args : List Expr) (r : Ref) (v : Value) : EvalM Result := do
  let (fin, raised) := ends
  let load := fun ps es => ev.args ps es >>= ev.loadArgs
  let give (res : Result) : EvalM Result := do
    dropPre
    fin 0 [] (Pure.pure res.owned) []
    Pure.pure res
  let equal := elementsEqual prog (ev.call · · (fun _ _ => Pure.pure ()) fun _ => Pure.pure ()) fuel
  match v with
  | .list .. | .listIter .. | .view .. =>
    listCall equal (Interp.placeTy prog env p) ev.operand (loadResult ev.load ev.getter) ev.destroy
      (copied prog fuel ev) (if ownsInits prog false then some (movedElement prog fuel ev (Interp.placeTy prog env p)) else none)
      dropPre (fin 0 [] · []) fuel r m (args.map ev.argument)
  | .pointer target => do
    let t := Interp.placeTy prog env p
    let held := t.bind fun | .listIter u _ => some u | _ => none
    give (← pointerCall t target m args load
      { destroy := ev.destroy, move := moved prog fuel ev held, blank := fun t => blankOf prog fuel t })
  | .struct s _ => do
    if m == fieldEquality then
      compareFields prog (equal true) r (sideOf ev.placeRef ev.expr) args dropPre (fin 0 [] · [])
    else
    let some fd := (findStruct prog s).bind (findMethod · m) | unsetMethod s m
    let some (self, ps) := methodParams fd args | stuck "a method with no self"
    let rest ← ev.args (if s.startsWith typeMark then ps.map fun p => if p.conv == .mutable then p else standing p else ps) args
    let args ← ev.loadArgs (receiverPending prog fd self p r :: rest)
    dropPre
    ev.call fd args (fun r as => fin 1 rest (Pure.pure r.owned) as) (raised 1 rest)
  | .string s => do
    unless ["copy", "__iter__", "$reading", "$moveIterator"].contains m do
      stuck s!"unknown method {m} of a view of a text"
    dropPre
    fin 0 [] (Pure.pure .none) []
    Pure.pure (.ref (← alloc (.string s)))
  | _ => stuck "a method call on a value that is not a struct"

theorem evalCall_method [NoCopies prog] (moves : ownsInits prog false = false) {x m : Name} {args : List Expr} {b : Binding} {u : Ty}
    (look : env.lookup x = some b) (ty : b.ty = .list u) (is : listMethod m args.length = true)
    (bare : ∀ a ∈ args, Uncopied a) (pre early post : List Place) (temps : tempsList args = [] ∨ post = []) (d : Bool) (n : Nat) :
    ∃ (hid : CallTemps) (F : Ref → Value → EvalM Result), NoTemps hid ∧ evalCall prog (n + 2) env (.method (.var x) m args) pre early post d = nested 1 (do
      let r ← placeRef prog n env (.var x)
      let res ← readRef r (elements := false) >>= F r
      dropAll prog (n + 1) env post
      Pure.pure (if d && res matches .value _ then .value .none else res)) ∧
      (∀ r es cap, F r (.list es cap) = listChange prog n env (.list u) r m args (dropAll prog (n + 1) env pre)
        (Interp.finishCall (destroy prog (n + 1)) (dropAll prog (n + 1) env) early [] d hid [] 0 [] · [])) ∧
      ∀ r v, Flat v → (∀ es cap, v ≠ .list es cap) → F r v = stuck "a method call on a value that is not a struct" := by
  have facts : boundRangeMethod m = false ∧ (m == "__init__") = false ∧ (m == "$takeFirst") = false ∧ (m == "$move_at") = false ∧
      (m == "$swap_at") = false ∧ (m == pointerMaker) = false ∧
      ["unsafe_ptr", "unsafe_ptr_mut", "as_c_string_span", "_storage_ptr", "_unsafe_next_uninit_ptr"].contains m = false ∧ BinOp.ofMethod m = none ∧
      (m != "unsafe_ptr") = true ∧ makesHeld m = false ∧ (m == heldShown) = false ∧
      (m == unsetResize) = false := by
    rcases listMethod_cases is with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₈, f₇, f₉, g₁, g₂, g₃⟩ := facts
  have shown (t : Option Ty) (r : Ref) : Interp.shownPointer t m r = Pure.pure Option.none := by
    simp only [Interp.shownPointer, f₉, Bool.true_or, ite_true]
  have place : Interp.placeTy prog env (.var x) = some (.list u) := by rw [Interp.placeTy, look, Option.map_some, ty]
  have writes : Interp.writesBack prog env (.method (.var x) m args) = false := by
    unfold Interp.writesBack
    simp only [place]
  have dies : Interp.diesFirst prog env (.method (.var x) m args) = true := by
    simp only [Interp.diesFirst, raisesAtTop, place, Bool.not_false]
  have pointer (r : Ref) : Interp.elementPointer m r = Pure.pure Option.none := by
    unfold Interp.elementPointer
    simp only [f₈, Bool.false_eq_true, ite_false]
  have none := methodTemps_none (p := .var x) (m := m) temps
  have keep : post.filter (!((callTemps (.method (.var x) m args) post).filled ++ (callTemps
      (.method (.var x) m args) post).shown).flatten.contains ·) = post := by
    rw [none.flat]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  have seq : seqMethodCall prog env (.var x) m = false := by unfold seqMethodCall; rw [f₇]; rfl
  let hid := callTemps (.method (.var x) m args) post
  let ends := callEnds (destroy prog (n + 1)) (dropAll prog (n + 1) env) (fun ps => do dropAll prog (n + 1) env (← ps.filterM (diesRaised env)))
    (.method (.var x) m args) early [] post d hid
  refine ⟨hid, onReceiver prog env (n + 1) (evaluators prog (n + 1) env) ends (dropAll prog (n + 1) env pre) (.var x) m args, none, ?_, ?_, ?_⟩
  · rw [evalCall]
    simp only [writes, dies, Bool.and_true, pointer, keep, lateDrops, methodCallWith, receiverOf, builtinMethod, f₁, f₂, f₃, f₄, f₅, f₆, g₁, g₂, g₃, shown, seq, Bool.false_eq_true, ite_false,
      Bool.false_and, Bool.or_false, pure_bind, bind_assoc]
    rfl
  · intro r es cap
    unfold onReceiver
    simp only [place, moves, copied_own, uncopied_args bare, Bool.false_eq_true, ite_false]
    exact listCall_eq is
  · intro r v f no
    cases v <;> first | rfl | exact absurd rfl (no _ _) | (simp [Flat] at f; done)

theorem evalCall_method_zero {x m : Name} {args : List Expr} (is : listMethod m args.length = true) (pre early post : List Place) (d : Bool) :
    evalCall prog 1 env (.method (.var x) m args) pre early post d = nested 1 (fail .outOfFuel) := by
  have facts : boundRangeMethod m = false ∧ (m == "__init__") = false := by
    rcases listMethod_cases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by decide, by decide⟩
  rw [evalCall]
  simp only [methodCallWith, builtinMethod, facts.1, facts.2, evaluators, Bool.false_eq_true, ite_false, pure_bind]
  rfl

/-- What a call of `len` does. -/
theorem evalCall_len {a : Expr} (plain : plainCallee prog "len" = true)
    (pre early post : List Place) (temps : tempsList [a] = [] ∨ post = [])
    (k : findFun prog "len" = none) (d : Bool) (n : Nat) :
    ∃ hid, NoTemps hid ∧ evalCall prog (n + 1) env (.call "len" [a]) pre early post d = nested 1 (do
      let v ← Interp.lenOf (evalListArg prog n env a false)
      dropAll prog n env pre
      Interp.finishCall (destroy prog n) (dropAll prog n env) early [] d hid [] 0 [] (Pure.pure .none) []
      dropAll prog n env post
      Pure.pure (.value (if d then .none else v))) := by
  simp only [plainCallee, Bool.and_eq_true] at plain
  have struct : calleeStruct prog "len" = none := by simpa using plain.1.1.1.1
  have method : calleeMethod "len" = none := by simpa using plain.1.1.1.2.1
  have turns : (calleeTurns "len").1 = [] := by simpa using plain.1.1.2
  have callee : findCallee prog "len" = none := by unfold findCallee; rw [k, method]
  have writes : Interp.writesBack prog env (.call "len" [a]) = false := by
    unfold Interp.writesBack
    simp only [struct, callee, Option.any_none]
  refine ⟨callTemps (.call "len" [a]) post, callTemps_none temps, ?_⟩
  have keep : post.filter (!((callTemps (.call "len" [a]) post).filled ++ (callTemps
      (.call "len" [a]) post).shown).flatten.contains ·) = post := by
    rw [(callTemps_none temps).flat]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  have none₁ : Check.stringOp "len" = none := by decide
  have start (p : String) (c : Char) (e : p.toList = [c]) (ne : c ≠ 'l') : "len".startsWith p = false := by
    rw [String.startsWith_string_eq_false_iff, e]
    rintro ⟨_, e⟩
    exact ne (List.cons.inj e).1
  have ordinary : plainName "len" = true := by
    simp only [plainName, start "$" '$' rfl (by decide), start "#" '#' rfl (by decide), method]
    decide +kernel
  have none₂ : Check.numInPlaceOp "len" = none :=
    Option.map_eq_none_iff.mp (plainName_external ordinary).2.1
  have none₃ : VectorCall.ofName? "len" = none := by decide +kernel
  have none₄ : Check.hashSig "len" = none := by rfl
  have none₅ : Check.numberSig "len" = none := by rfl
  have none₆ : Check.inputSig "len" = none := by rfl
  have none₇ : Check.tableSig "len" = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
  have none₈ : Check.systemCall? "len" = none := by decide +kernel
  have none₉ : Check.foreignSig "len" = none := by decide +kernel
  have none₀ : atomicStep? "len" = none := by decide +kernel
  have dies : Interp.diesFirst prog env (.call "len" [a]) = true := by
    simp only [Interp.diesFirst, raisesAtTop, k, struct, Option.any_none, Bool.not_false]
  rw [evalCall]
  simp only [writes, dies, Bool.and_true, keep, lateDrops, callEnds, struct, callee, turns, builtinResult, none₁, none₂, none₃, none₄, none₅, none₆, none₇, none₈, none₉, none₀,
    Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
  congr 1
  split
  · contradiction
  simp only [seqRight_eq_bind, bind_assoc]
  cases d <;> rfl

end MojoGrimoire.Soundness.Ended
