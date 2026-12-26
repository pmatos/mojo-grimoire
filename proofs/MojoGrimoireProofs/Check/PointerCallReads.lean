import MojoGrimoire.Check.PointerCalls
import MojoGrimoireProofs.Check.PointerReads

/-!
What a call may change through the pointers in its operands (#1822), for
values that hold none and are no view: nothing. The fragments whose soundness
is proved have only such values, so every step that records these changes does
nothing there.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a value of the type `t` leads a call to no place of another variable: it holds no pointer and
is no view of elements. -/
def reachesNothing (t : Ty) : Bool := !holdsPointer t && !(t matches .listIter _ (.view _))

theorem reachesNothing_of {t : Ty} (pointer : holdsPointer t = false) (view : isView t = false) :
    reachesNothing t = true := by
  unfold reachesNothing
  rw [pointer]
  cases t with
  | listIter u k => cases k <;> first | rfl | cases view
  | _ => rfl

theorem reachesNothing_plain {t : Ty} (h : reachesNothing t = true) : holdsPointer t = false := by
  simp only [reachesNothing, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

theorem reachedBy_plain (prog : Program) {t : Ty} (h : reachesNothing t = true) (e : Expr) :
    reachedBy prog t e = pure [] := by
  have plain := reachesNothing_plain h
  unfold reachedBy
  simp only [plain, Bool.false_eq_true, ite_false]
  cases t with
  | listIter u k =>
    cases k <;> first
      | (split <;> rfl)
      | exact absurd h (by simp [reachesNothing])
  | _ => split <;> rfl

theorem reachThrough_plain (prog : Program) {t : Ty} (h : reachesNothing t = true) (e : Expr) :
    reachThrough prog t e = pure () := by
  simp only [reachThrough, reachedBy_plain prog h, pure_bind]
  rfl

theorem reachWhen_plain (prog : Program) {t : Ty} (h : reachesNothing t = true) (e : Expr) (calls : Ty → Bool) :
    reachWhen prog e t calls = pure t := by
  simp only [reachWhen, reachThrough_plain prog h]
  split <;> rfl

/-- A place read by reference is not copied, so nothing changes. -/
theorem reachWhen_ref (prog : Program) (e : Expr) (t : Ty) (calls : Ty → Bool) :
    reachWhen prog e t (!true && calls ·) = pure t := rfl

/-- The copy or the move of a value that holds no pointer changes nothing, though it is a call. -/
theorem reachWhen_copy (prog : Program) {t : Ty} (h : holdsPointer t = false) (asRef : Bool) (e : Expr) :
    reachWhen prog e t (!asRef && copyCalls prog ·) = pure t := by
  cases t with
  | struct s => exact reachWhen_plain prog (reachesNothing_of h rfl) e _
  | _ => simp only [reachWhen, copyCalls, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]

theorem readsOnly_plain {t : Ty} (h : holdsPointer t = false) : readsOnly t = false := by
  cases t with
  | listIter u k => cases k <;> first | rfl | simp [holdsPointer] at h
  | _ => rfl

theorem convertPointer_plain (prog : Program) {t : Ty} (h : holdsPointer t = false) (e : Expr) :
    convertPointer prog t e = pure () := by
  simp only [convertPointer, readsOnly_plain h]
  rfl

theorem reachedArgs_plain (prog : Program) : ∀ {prms : List Param}, (∀ p ∈ prms, reachesNothing p.ty = true) →
    ∀ args : List Expr, reachedArgs prog prms args = pure []
  | [], _, _ => by simp only [reachedArgs]
  | _ :: _, _, [] => by simp only [reachedArgs]
  | prm :: prms, h, a :: args => by
    simp only [reachedArgs, reachedBy_plain prog (h prm (.head _)), pure_bind,
      reachedArgs_plain prog (prms := prms) (fun p mem => h p (.tail _ mem)) args]
    rfl

/-- A call whose parameters lead nowhere changes nothing through its arguments. -/
theorem reachedByCall_plain (prog : Program) (callee : Name) {prms : List Param}
    (h : ∀ p ∈ prms, reachesNothing p.ty = true) (args : List Expr) : reachedByCall prog callee prms args = pure [] := by
  unfold reachedByCall
  split
  · exact reachedArgs_plain prog h args
  · refine reachedArgs_plain prog (fun p mem => ?_) _
    obtain ⟨⟨p, a⟩, kept, rfl⟩ := List.mem_map.mp mem
    exact h p (List.of_mem_zip (List.mem_filter.mp kept).1).1

theorem preparedArgs_plain (prog : Program) : ∀ {prms : List Param}, (∀ p ∈ prms, holdsPointer p.ty = false) →
    ∀ args : List Expr, preparedArgs prog prms args = pure []
  | [], _, _ => by simp only [preparedArgs]
  | _ :: _, _, [] => by simp only [preparedArgs]
  | prm :: prms, h, a :: args => by
    simp only [preparedArgs, h prm (.head _), pure_bind,
      preparedArgs_plain prog (prms := prms) (fun p mem => h p (.tail _ mem)) args]
    rfl

theorem prepareArgs_plain (prog : Program) {prms : List Param} (h : ∀ p ∈ prms, holdsPointer p.ty = false)
    (args : List Expr) : prepareArgs prog prms args = pure () := by
  simp only [prepareArgs, preparedArgs_plain prog h, pure_bind]
  rfl

/-- A method of a value that leads nowhere changes nothing through it. -/
theorem reachedReceiver_plain (prog : Program) {t : Ty} (h : reachesNothing t = true) (m : Name)
    (iter : (t matches .listIter ..) = false) (e : Expr) : reachedReceiver prog t m e = pure [] := by
  unfold reachedReceiver
  rw [reachedBy_plain prog h]
  cases looksOnly t m
  · rfl
  · simp only [ite_true]
    split
    · rfl
    · cases t with
      | listIter u k => cases iter
      | _ => rfl

/-- A call whose receiver and arguments lead nowhere changes nothing through them. -/
theorem reachedCall_plain (prog : Program) {t : Ty} (h : reachesNothing t = true) (m : Name) (sig : Signature)
    (params : ∀ p ∈ sig.params, reachesNothing p.ty = true) (iter : (t matches .listIter ..) = false) (p : Place)
    (args : List Expr) : reachedCall prog t m sig p args = pure [] := by
  simp only [reachedCall, reachedReceiver_plain prog h m iter, reachedArgs_plain prog params, pure_bind]
  split <;> rfl

/-- Reading an element of a list or an array of values that lead nowhere changes nothing. -/
theorem reachedElement_plain (prog : Program) {t : Option Ty} (h : ∀ u, t = some u → holdsPointer u = false)
    (p : Place) : reachedElement prog t p = pure () := by
  cases t with
  | none => rfl
  | some u =>
    simp only [reachedElement, h u rfl, Bool.false_and, Bool.false_eq_true, ite_false]

end MojoGrimoire.Check
