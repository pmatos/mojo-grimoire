import MojoGrimoire.Soundness.InitializerErase

/-!
The scalar typing derivation for an expression independent of the receiver
uses only ordinary parameters. Removing the receiver preserves the roots
of all mutable arguments, including their distinctness.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State} {v : VarState}
  {e : Expr} {t : Ty}

theorem ReceiverFrame.findOrdinary (frame : ReceiverFrame name ps s v)
    {x : Name} (ne : x ≠ "self") :
    s.vars.find? (·.name == x) = (ps.reverse.map paramState).find? (·.name == x) := by
  rw [frame.vars, List.find?_append]
  simp [frame.named, Ne.symm ne]

theorem ReceiverFrame.roots (frame : ReceiverFrame name ps s v) :
    varRoot s.vars = varRoot (ps.reverse.map paramState) := by
  funext x
  by_cases ne : x = "self"
  · subst x
    have absent : (ps.reverse.map paramState).find? (·.name == "self") = none := by
      simpa [frame.named] using frame.skip
    simp only [varRoot, frame.found, frame.out, absent]
  · simp only [varRoot, frame.findOrdinary ne]

theorem ReceiverFrame.changeable (frame : ReceiverFrame name ps s v) {args : List Expr}
    {params : List Param} (h : MutChangeable s.vars args params) :
    MutChangeable (ps.reverse.map paramState) args params := by
  intro x mem w found
  apply h x mem w
  rw [frame.vars, List.find?_append, found]
  rfl

theorem ReceiverFree.restrict (free : ReceiverFree prog e) (frame : ReceiverFrame name ps s v)
    (typed : ScalarTyped prog s.vars e t) :
    ScalarTyped prog (ps.reverse.map paramState) e t := by
  induction free generalizing t with
  | int n => cases typed; exact .int n
  | bool b => cases typed; exact .bool b
  | var other =>
    cases typed with
    | var found access scalar init =>
      rw [frame.findOrdinary other] at found
      exact .var found access scalar init
    | refVar found access =>
      rw [frame.findOrdinary other] at found
      obtain ⟨p, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      rw [← eq] at access
      exact absurd access (paramState_notAlias p _ _ _ _)
    | field _ _ _ notVar => exact absurd rfl (notVar _)
  | unary _ ih =>
    cases typed with
    | unary arg nc checked => exact .unary (ih arg) nc checked
  | binary _ _ left right =>
    cases typed with
    | binary a b lc rc checked => exact .binary (left a) (right b) lc rc checked
  | @call f fd args other callee ordinary _ ih =>
    cases typed with
    | call called unbound result arity typed places exclusive changeable =>
      cases Option.some.inj (callee.found.symm.trans called.found)
      rw [frame.findOrdinary other] at unbound
      rw [frame.roots] at exclusive
      refine .call callee unbound result arity ?_ places exclusive (frame.changeable changeable)
      intro a p mem _
      obtain ⟨ha, hp⟩ := List.of_mem_zip mem
      refine ih a ha (typed a p mem ?_)
      intro forwarded
      obtain ⟨S, ty⟩ := structParam_ty forwarded.1
      have scalar := (scalarParam_parts (ordinary p hp)).2
      rw [ty] at scalar
      rcases scalar with h | h <;> cases h
    | len _ builtin | lenList _ builtin | print _ builtin =>
      rw [callee.found] at builtin
      cases builtin
    | construct found =>
      rw [findStruct_free callee.free] at found
      cases found

end MojoGrimoire.Soundness
