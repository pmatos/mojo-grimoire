import MojoGrimoireProofs.Soundness.ListArgs
import MojoGrimoireProofs.Soundness.ListStore
import MojoGrimoireProofs.Soundness.ScalarCallValue
import MojoGrimoireProofs.Soundness.Uncopied

/-! A list method, which is no operator method, resolves its receiver, a list variable that is no
reference, and evaluates any scalar operand before updating the selected list cell. -/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A list method of a variable first locates its list and evaluates its
arguments. Those arguments may overwrite scalars, and the method's own
update determines its final store. Discarding the scalar or `None`
result does not alter that store. -/
theorem evalListMethod {prog : Program} {env : Env} {m : Machine} {x name : Name} {b : Binding}
    {es : Storage Value} {loc cap : Nat} {u t : Ty} {args : List Expr} {Arg : List Value → Prop}
    {post : Array Value → Prop} (structs : PlainStructs prog)
    (lookup : env.lookup x = some b) (root : b.ref = ⟨loc, []⟩) (ty : b.ty = .list u)
    (text : isView (.list u) = false)
    (slot : m.store[loc]? = some (.list es cap))
    (plain : name = "append" ∨ name = "pop") (bare : ∀ a ∈ args, Uncopied a) (fuel : Nat) (discard : Bool)
    (arg : ∀ n < fuel, ListArgs prog n env m Arg args)
    (shape : ∀ vs, Arg vs → name = "append" ∧ (∃ v, vs = [v]) ∨ name = "pop" ∧ (vs = [] ∨ ∃ v, vs = [v]))
    (kept : ∀ s : Machine, Overwrites env m.store s.store → s.store[loc]? = some (.list es cap))
    (method : ∀ vs s, Arg vs → Overwrites env m.store s.store →
      Executes (listMethodOn ⟨loc, []⟩ es cap name vs) s (fun r store => Returns t r ∧ post store)) :
    Executes (evalCall prog fuel env (.method (.var x) name args) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else t) r ∧ post store) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    have temps : callTemps (.method (.var x) name args) [] = ⟨[], []⟩ := rfl
    have lateNone (backs : Bool) : lateDrops backs [] = ([], []) := by cases backs <;> rfl
    have dies : diesFirst prog env (.method (.var x) name args) = true := by
      simp [diesFirst, raisesAtTop, Interp.placeTy, lookup, ty]
    rw [evalCall]
    simp only [temps, dies, Bool.and_true, List.filter_nil, lateNone, callEnds]
    apply Executes.nested 1
    have call (raised : Nat → List Pending → List Interp.Arg → EvalM Unit) :
        Executes (methodCallWith prog env n (evaluators prog n env)
          (Interp.finishCall (destroy prog n) (dropAll prog n env) [] [] discard ⟨[], []⟩ [], raised)
          (dropAll prog n env []) (.var x) name args) m (fun r store => Returns t r ∧ post store) := by
      have builtin (locate load source) :
          builtinMethod prog env locate load source (.var x) name args = pure none := by
        rcases plain with rfl | rfl <;> rfl
      have notFirst : (name == "$takeFirst") = false := by rcases plain with rfl | rfl <;> rfl
      have notMove : (name == "$move_at" || name == "$swap_at") = false := by rcases plain with rfl | rfl <;> rfl
      have notOperator : BinOp.ofMethod name = none := by rcases plain with rfl | rfl <;> rfl
      unfold methodCallWith
      simp only [builtin, pure_bind, notFirst, notMove, seqMethodCall, notOperator, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ite_false]
      cases n with
      | zero => exact Executes.out _ _
      | succ k =>
        apply (readVariableRef lookup prog k m).bindExec
        rw [root]
        have notPointer : (name == Check.pointerMaker) = false := by rcases plain with rfl | rfl <;> rfl
        simp only [notPointer, Bool.false_eq_true, ite_false]
        have notBuffer : ["unsafe_ptr", "unsafe_ptr_mut", "as_c_string_span", "_storage_ptr", "_unsafe_next_uninit_ptr"].contains name = false := by
          rcases plain with rfl | rfl <;> rfl
        have noBytes (t : Option Ty) (r : Ref) : Interp.shownPointer t name r = pure none := by
          have other : (name != "unsafe_ptr") = true := by rcases plain with rfl | rfl <;> rfl
          simp only [Interp.shownPointer, other, Bool.true_or, ite_true]
        have noElement (r : Ref) : Interp.elementPointer name r = pure none := by
          unfold Interp.elementPointer
          simp only [notBuffer, Bool.false_eq_true, ite_false]
        simp only [noElement, noBytes, pure_bind]
        have notHeld : (Check.makesHeld name || name == Check.heldShown) = false := by rcases plain with rfl | rfl <;> rfl
        have notUnset : (name == Check.unsetResize) = false := by rcases plain with rfl | rfl <;> rfl
        simp only [notHeld, notUnset, Bool.false_eq_true, ite_false]
        apply (readListRoot slot).bindExec
        have placed : Interp.placeTy prog env (.var x) = some (.list u) := by
          simp [Interp.placeTy, lookup, ty]
        have noMoves : ownsInits prog false = false := by
          simp only [ownsInits, declaresInit, Bool.false_eq_true, ite_false, List.any_eq_false]
          intro sd mem
          simp [(structs.noInits sd mem).2]
        rw [placed, noMoves, uncopied_args bare]
        exact listCall_plain (t := .list u) text plain
          (listArgs_plain (loadGetter prog k env) (destroy prog k) _ (k + 1) plain (arg k (by omega)))
          (fun s => dropEmptyRead prog (k + 1) env s)
          (fun r s returned => finishReturned returned prog (k + 1) env discard s)
          fun vs s given grown => ⟨shape vs given, kept s grown, method vs s given grown⟩
    refine (call _).bind fun r s ⟨returned, stored⟩ => ?_
    apply (dropEmptyRead prog n env s).bindExec
    obtain ⟨w, rfl, typed⟩ := returned
    cases discard
    · exact Executes.pure ⟨⟨w, rfl, typed⟩, stored⟩
    · exact Executes.pure ⟨⟨.none, rfl, .inl ⟨rfl, rfl⟩⟩, stored⟩

/-- A checked list receiver is a writable list variable, initialized when the
checker enforces initialization. -/
def ListReceiver (strict : Prop) (vars : List VarState) (x : Name) (u : Ty) : Prop :=
  ∃ v, vars.find? (·.name == x) = some v ∧ ScalarAccess v.access ∧ v.ty = .list u ∧
    (u = .int ∨ u = .bool) ∧ v.access ≠ .readOnly ∧ (strict → initialized v.uninit [] = true)

/-- A list method of an initialized local keeps the frame when its
replacement has the same element type. Its argument can write scalars,
and the method changes only the list's own root. -/
theorem evalListMethodFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x name : Name} {strict : Prop} {u t : Ty} {args : List Expr} {Arg : List Value → Prop}
    (frame : ScalarFrame prog m.store vars env)
    (receiver : ListReceiver strict vars x u) (live : strict)
    (plain : name = "append" ∨ name = "pop") (bare : ∀ a ∈ args, Uncopied a) (fuel : Nat) (discard : Bool)
    (arg : (u = .int ∨ u = .bool) → ∀ n < fuel, ListArgs prog n env m Arg args)
    (shape : ∀ vs, Arg vs → name = "append" ∧ (∃ v, vs = [v]) ∨ name = "pop" ∧ (vs = [] ∨ ∃ v, vs = [v]))
    (method : ∀ loc es cap vs s, s.store[loc]? = some (.list es cap) → es.Counted →
      (∀ w ∈ es.toList, ScalarValue u w) → Arg vs →
      Executes (listMethodOn ⟨loc, []⟩ es cap name vs) s (fun r store => Returns t r ∧
        ∃ ws width, store = s.store.set! loc (.list ws width) ∧ ws.Counted ∧ ∀ w ∈ ws.toList, ScalarValue u w)) :
    Executes (evalCall prog fuel env (.method (.var x) name args) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else t) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  obtain ⟨v, found, access, list, elem, writable, init⟩ := receiver
  have nameEq : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  obtain ⟨loc, w, lookup, slot, cell⟩ :=
    frame.lookupLocal (List.mem_of_find?_eq_some found) access (fun S eq => by rw [list] at eq; cases eq)
  have complete := cell.full (init live)
  rw [list] at complete
  cases complete with
  | scalar typed => cases typed
  | @list _ es cap _ counted typed =>
    obtain ⟨_, lookup⟩ := lookup
    have named := frame.seenNamed found (nameEq ▸ lookup)
    have nameLookup : env.lookup x = some (varBinding loc v _) := nameEq ▸ lookup
    refine evalListMethod frame.structs nameLookup rfl list (by rcases elem with rfl | rfl <;> rfl) slot plain bare fuel discard (arg elem) shape
      (fun s grown => grown.list slot) ?_
    intro vs s given grown
    apply (method loc es cap vs s (grown.list slot) counted typed given).weaken
    rintro r _ ⟨returned, ws, width, updated, whole, scalars⟩
    have kept := ScalarFrame.writeSame (cap := width) (frame.overwrite grown) (nameEq.symm ▸ found) lookup writable
      (cell.replaceList list elem whole scalars)
    exact ⟨returned, updated.symm ▸ kept,
      (Confined.ofOverwrites grown).trans (updated.symm ▸ Confined.set (.list ws width) ⟨_, named, rfl⟩
        fun _ _ eq => by rw [grown.list slot] at eq; cases eq)⟩

/-- Evaluating the one argument of a list method gives a scalar of its
expected type and preserves the receiver. -/
theorem listMethodArg {prog : Program} {vars : List VarState} {env : Env} {m : Machine} {a : Expr} {u : Ty}
    {fuel : Nat} (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (typed : ScalarTyped prog vars a u) (scalar : u = .int ∨ u = .bool) :
    ListArgs prog fuel env m (fun vs => ∃ w, vs = [w] ∧ ScalarValue u w) [a] := by
  have value : ValueTy u := by rcases scalar with h | h <;> simp [ValueTy, h]
  exact .inr ⟨a, u, rfl, typed.plain.2, fun w typed => ⟨w, rfl, typed⟩, scalar, (frame.eval calls typed value).operand⟩

/-- `append` adds the typed scalar to its list and preserves the frame. -/
theorem evalAppendFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x : Name} {strict : Prop} {u : Ty} {e : Expr} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (receiver : ListReceiver strict vars x u) (live : strict) (typed : ScalarTyped prog vars e u) (discard : Bool) :
    Executes (evalCall prog fuel env (.method (.var x) "append" [e]) [] [] [] discard) m
      (fun r store => Returns .noneType r ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  have run := evalListMethodFrame (name := "append") (t := .noneType) frame receiver live
    (.inl rfl) (List.forall_mem_singleton.mpr (ScalarTypedAs.uncopied typed)) fuel discard
    (fun elem n lt => listMethodArg frame (calls.mono (Nat.le_of_lt lt)) typed elem)
    (fun _ given => .inl ⟨rfl, given.imp fun _ h => h.1⟩)
  refine (run ?_).weaken (by simp only [ite_self]; exact fun _ _ facts => facts)
  intro loc es cap vs s slot counted contents given
  obtain ⟨w, rfl, valued⟩ := given
  refine (appendRoot slot w).weaken ?_
  rintro _ _ ⟨rfl, updated⟩
  refine ⟨⟨_, rfl, .inl ⟨rfl, rfl⟩⟩, _, _, updated, counted_buffer (counted.push w) _, fun a mem => ?_⟩
  rw [toList_buffer, Storage.toList_push] at mem
  rcases List.mem_append.mp mem with old | new
  · exact contents a old
  · rw [List.mem_singleton.mp new]
    exact valued.narrow

/-- `pop()` removes and returns the last scalar; the list keeps its type. -/
theorem evalPopLastFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x : Name} {strict : Prop} {u : Ty} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env)
    (receiver : ListReceiver strict vars x u) (live : strict) (discard : Bool) :
    Executes (evalCall prog fuel env (.method (.var x) "pop" []) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else u) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  refine evalListMethodFrame (Arg := (· = [])) frame receiver live (.inr rfl) (by simp) fuel
    discard (fun _ _ _ => .inl ⟨rfl, rfl⟩) (fun _ given => .inr ⟨rfl, .inl given⟩) ?_
  intro loc es cap vs s slot counted contents given
  subst vs
  refine (popLastRoot slot contents).weaken fun _ _ ⟨returned, updated⟩ =>
    ⟨returned, _, _, updated, counted_buffer (counted.take _) _, fun w mem => contents w ?_⟩
  rw [toList_buffer, Storage.toList_take] at mem
  exact List.mem_of_mem_take mem

/-- `pop(i)` locates and removes an element whose index is in bounds. Its
index expression may overwrite scalar locals, while the list keeps its
element type after removing the element. -/
theorem evalPopIndexFrame {prog : Program} {env : Env} {m : Machine} {vars : List VarState}
    {x : Name} {strict : Prop} {u : Ty} {i : Expr} {fuel : Nat}
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel)
    (receiver : ListReceiver strict vars x u) (live : strict) (typed : ScalarTyped prog vars i .int) (discard : Bool) :
    Executes (evalCall prog fuel env (.method (.var x) "pop" [i]) [] [] [] discard) m
      (fun r store => Returns (if discard then .noneType else u) r ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  refine evalListMethodFrame frame receiver live (.inr rfl)
    (List.forall_mem_singleton.mpr (ScalarTypedAs.uncopied typed)) fuel discard
    (fun _ n lt => listMethodArg frame (calls.mono (Nat.le_of_lt lt)) typed (.inl rfl))
    (fun _ given => .inr ⟨rfl, .inr (given.imp fun _ h => h.1)⟩) ?_
  intro loc es cap vs s slot counted contents given
  obtain ⟨w, rfl, valued⟩ := given
  refine (popIndexRoot slot contents w valued).weaken fun _ _ ⟨returned, j, _, updated⟩ =>
    ⟨returned, _, _, updated, counted_buffer (Storage.Counted.ofList _) _, fun w mem => ?_⟩
  rw [toList_buffer, Storage.toList_ofList] at mem
  obtain ⟨old, kept, rfl⟩ := List.mem_map.mp mem
  exact (contents old (List.mem_of_mem_eraseIdx kept)).narrow

end MojoGrimoire.Soundness
