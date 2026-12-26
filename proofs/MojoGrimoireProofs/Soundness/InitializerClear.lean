import MojoGrimoireProofs.Soundness.InitializerFrame
import MojoGrimoireProofs.Soundness.ScalarEval

/-!
When a returned construction does not read the receiver, its arguments
run after the old receiver has been cleared. The parameters stay in scope,
and none can be a local reference into the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {s s' : Check.State} {name : Name} {ps : List Param} {v w : VarState}

theorem ReceiverFrame.find_other (frame : ReceiverFrame name ps s v)
    (next : ReceiverFrame name ps s' w) {x : Name} (other : x ≠ "self") :
    s'.vars.find? (·.name == x) = s.vars.find? (·.name == x) := by
  simp [frame.vars, next.vars, List.find?_append, frame.named, next.named, Ne.symm other]

theorem ReceiverFrame.roots (frame : ReceiverFrame name ps s v)
    (next : ReceiverFrame name ps s' w) : varRoot s'.vars = varRoot s.vars := by
  funext x
  have root : ∀ {s : Check.State} {v}, ReceiverFrame name ps s v → varRoot s.vars x = x :=
    fun frame => ScalarCheck.PlainVar.root fun u found => frame.noAlias u (List.mem_of_find?_eq_some found)
  exact (root next).trans (root frame).symm

theorem ReceiverFrame.changeable (frame : ReceiverFrame name ps s v)
    (next : ReceiverFrame name ps s' w) {args : List Expr} {params : List Param}
    (h : MutChangeable s.vars args params) : MutChangeable s'.vars args params := by
  intro x mem u found
  by_cases eq : x = "self"
  · subst x
    rw [next.found] at found
    cases found
    rw [next.out, ← frame.out]
    exact h _ mem v frame.found
  · rw [frame.find_other next eq] at found
    exact h x mem _ found

theorem ReceiverFrame.forwarded (frame : ReceiverFrame name ps s v)
    (next : ReceiverFrame name ps s' w) {a : Expr} {prm : Param}
    (h : Forwarded prog s.vars a prm) : Forwarded prog s'.vars a prm := by
  obtain ⟨borrow, p, x, u, e, root, found, read, tail⟩ := h
  have other : x ≠ "self" := by
    rintro rfl
    rw [frame.found] at found
    cases found
    rw [frame.out] at read
    cases read
  exact ⟨borrow, p, x, u, e, root, (frame.find_other next other).trans found, read, tail⟩

theorem placeRoot_reads : ∀ {p : Place} {x : Name},
    placeRoot p = some x → placeReads x p = true
  | .var _, _, h => by simp [placeRoot] at h; simp [placeReads, h]
  | .field q _, _, h => by
    simp only [placeRoot] at h
    simp only [placeReads, placeRoot_reads (p := q) h]
  | .index .., _, h | .transferred _, _, h => by simp [placeRoot] at h

/-- Changing the initialization state of the receiver preserves the type
of any expression that does not read it, including in nested calls. -/
theorem ScalarTypedAs.withReceiver {strict : Prop} {e : Expr} {t : Ty}
    (typed : ScalarTypedAs prog strict s.vars e t) (frame : ReceiverFrame name ps s v)
    (next : ReceiverFrame name ps s' w) (independent : exprReads "self" e = false) :
    ScalarTypedAs prog strict s'.vars e t := by
  have absent {x : Name} (free : s.vars.find? (·.name == x) = none) :
      s'.vars.find? (·.name == x) = none := by
    have other : x ≠ "self" := by
      rintro rfl
      rw [frame.found] at free
      cases free
    exact (frame.find_other next other).trans free
  have reads {f : Name} {args : List Expr} (no : exprReads "self" (.call f args) = false) :
      ∀ a ∈ args, exprReads "self" a = false := by
    simpa [exprReads, List.any_eq_false] using no
  induction typed with
  | int n => exact .int n
  | bool b => exact .bool b
  | var found access scalar init =>
    simp [exprReads, placeReads] at independent
    exact .var ((frame.find_other next independent).trans found) access scalar init
  | refVar found access _ _ =>
    exact absurd access (frame.noAlias _ (List.mem_of_find?_eq_some found) _ _ _ _)
  | elem found access list scalar init _ ih =>
    simp [exprReads, placeReads] at independent
    exact .elem ((frame.find_other next independent.1).trans found) access list scalar init
      (ih independent.2)
  | call callee unbound result arity _ places exclusive changeable ih =>
    refine .call callee (absent unbound) result arity ?_ places
      (by rwa [frame.roots next]) (frame.changeable next changeable)
    intro a prm mem notForward
    exact ih a prm mem (fun h => notForward (frame.forwarded next h))
      (reads independent a (List.of_mem_zip mem).1)
  | len free builtin unbound _ ih =>
    exact .len free builtin (absent unbound) (ih (by simpa [exprReads] using independent))
  | lenList free builtin unbound found access list init =>
    simp [exprReads, placeReads] at independent
    exact .lenList free builtin (absent unbound)
      ((frame.find_other next independent).trans found) access list init
  | print free builtin unbound arity _ scalar ih =>
    exact .print free builtin (absent unbound) arity
      (fun a t mem => ih a t mem (reads independent a (List.of_mem_zip mem).1)) scalar
  | unary _ notCons plain checked ih =>
    exact .unary (ih (by simpa [exprReads] using independent)) notCons plain checked
  | binary _ _ lc rc notMat checked ih1 ih2 =>
    simp [exprReads] at independent
    exact .binary (ih1 independent.1) (ih2 independent.2) lc rc notMat checked
  | short _ lc decided still ih =>
    simp [exprReads] at independent
    exact .short (ih independent.1) lc decided still
  | @field p x _ _ found root param notVar typed scalar =>
    have other : x ≠ "self" := fun eq => by
      rw [exprReads, ← eq, placeRoot_reads root] at independent
      cases independent
    exact .field ((frame.find_other next other).trans found) root param notVar typed scalar
  | initializer found cons init eligible unbound arity _ places exclusive changeable ih =>
    refine .initializer found cons init eligible (absent unbound) arity ?_ places
      (by rwa [frame.roots next]) (frame.changeable next changeable)
    intro a prm mem notForward
    exact ih a prm mem (fun h => notForward (frame.forwarded next h))
      (reads independent a (List.of_mem_zip mem).1)
  | construct found cons noInit unbound arity _ ih =>
    exact .construct found cons noInit (absent unbound) arity
      (fun a d mem => ih a d mem (reads independent a (List.of_mem_zip mem).1))

/-- The arguments of a returned call that does not read the receiver can
still be evaluated when its initialization state changes. -/
theorem ArgsRun.withReceiver {fd : FunDecl} {args : List Expr} {env : Env}
    (run : ArgsRun prog s.vars env fd args) (frame : ReceiverFrame name ps s v)
    (next : ReceiverFrame name ps s' w) (independent : aliasesSelf [] (.call name args) = false) :
    ArgsRun prog s'.vars env fd args := by
  have reads : ∀ a ∈ args, exprReads "self" a = false := by
    simpa [aliasesSelf, readsAny, exprReads, List.any_eq_false] using independent
  have typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog s'.vars a prm →
      ScalarTyped prog s'.vars a prm.ty := by
    intro a prm mem no
    exact (run.typed a prm mem (fun h => no (frame.forwarded next h))).withReceiver frame next
      (reads _ (List.of_mem_zip mem).1)
  exact ⟨run.arity, typed, fun a p h no => evalTyped (typed a p h no), run.places,
    by rw [frame.roots next]; exact run.exclusive, frame.changeable next run.changeable⟩

end MojoGrimoire.Soundness
