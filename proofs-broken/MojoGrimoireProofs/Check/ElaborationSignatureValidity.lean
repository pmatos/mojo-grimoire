import MojoGrimoireProofs.Check.ElaborationValidation

/-!
Every free function and method of an accepted program has a successfully checked signature. The recorded order or its complete fallback visits each such declaration, including unused declarations.
-/

namespace MojoGrimoire.Check.TempPrefixPreservation

open MojoGrimoire.Core MojoGrimoire.Elab
open ValidationPreservation

theorem method_action (p : Program) (i j : Nat) (sd : StructDecl) (fd : FunDecl)
    (hs : p.structs[i]? = some sd) (hm : sd.methods[j]? = some fd) :
  (sd.name ++ "." ++ fd.name, fun st => checkMethod p false .flow st sd.name fd) ∈ declBodies p false .flow := by
  obtain ⟨ms,hd,mm⟩ := schedule_method p i j sd fd hs hm
  apply List.mem_flatMap.mpr
  refine ⟨.struct i ms,hd,?_⟩
  simp only [hs,List.mem_filterMap]
  exact ⟨.method j,mm,by simp [memberCheck,hm]⟩

theorem accepted_actions {p : Program} (ok : checkProgram p = .ok ()) :
  ∀ a ∈ declBodies p false .flow, ∃ r, a.2 .ends = .ok r := by
  change checkWithBodies p (Thunk.mk fun _ => elabProgram p) = .ok () at ok
  obtain ⟨first,_⟩ := (checks_iff _ _).mp ok
  obtain ⟨⟨missing,typed,flow⟩,_⟩ := (tiers_iff _ _ _).mp first
  exact ((flow_iff p false missing).mp flow).2.1
theorem accepted_free {p : Program} (ok : checkProgram p = .ok ()) (fd : FunDecl) (mem : fd ∈ p.funs) :
  checkSignature p fd = .ok () := by
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
  have run := accepted_actions ok _ (free_action p i fd found)
  change ∃ r, checkFun p false .flow .ends fd = .ok r at run
  obtain ⟨r,rr⟩ := run
  cases hn : checkFunctionName fd with
  | error err => simp only [checkFun,hn] at rr; cases rr
  | ok nameToken =>
    cases h : checkConventions fd.name fd.params with
    | error err => simp only [checkFun,hn,h] at rr; cases rr
    | ok uv =>
      apply body_signature p fd .flow .ends false false (some none)
      exact ⟨r, by simpa only [checkFun,hn,h,Bind.bind,Except.bind] using rr⟩

theorem accepted_method {p : Program} (ok : checkProgram p = .ok ()) (sd : StructDecl) (hs : sd ∈ p.structs)
    (fd : FunDecl) (hm : fd ∈ sd.methods) : checkSignature p fd = .ok () := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have run := accepted_actions ok _ (method_action p i j sd fd hi hj)
  change ∃ r, checkMethod p false .flow .ends sd.name fd = .ok r at run
  obtain ⟨r,rr⟩ := run
  cases h : checkSignature p fd with
  | error err => simp only [checkMethod,methodSignature,h,Bind.bind,Except.bind] at rr; cases rr
  | ok uv => cases uv; rfl

end MojoGrimoire.Check.TempPrefixPreservation
