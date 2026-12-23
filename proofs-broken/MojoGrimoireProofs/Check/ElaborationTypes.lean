import MojoGrimoireProofs.Check.ElaborationBodies
import MojoGrimoireProofs.Check.ProgramCases
import MojoGrimoire.Check.TypePhase

/-!
The declaration and member traversal of the type phase preserves successful
results under elaboration, including the complete ordered list of missing
returns. The hypothesis covers only bodies of the input program. All
signature, struct-resolution, copying and declaration-order decisions are
compared directly, including incomplete metadata and duplicate names.
-/

namespace MojoGrimoire.Check.ValidationPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation

theorem located_carries (w : Name) (a b : Except CheckError BodyResult) (h : Checks a b) : Carries id (located w a) (located w b) := by
  intro ms ok
  cases ha : a with
  | error err => rw [ha] at ok; cases ok
  | ok pair =>
    obtain ⟨r,events⟩ := pair
    obtain ⟨emitted,hb⟩ := h r events ha
    rw [ha] at ok
    simpa only [hb,located,id_eq] using ok

theorem sameMember {α : Type} (old new : Option MemberAction) (h : MemberSim TypeResults old new) (ms : List Rejection)
    (finish : List Rejection → Except Rejection α) : Carries id (appendMember old ms finish) (appendMember new ms finish) := by
  cases old with
  | none => cases new with
    | none => exact same _
    | some later => cases later; cases h
  | some first =>
    obtain ⟨w,c⟩ := first
    cases new with
    | none => cases h
    | some later =>
      obtain ⟨v,d⟩ := later
      obtain ⟨rfl,h⟩ := h
      exact seq (located_carries w _ _ h) fun _ => same _

theorem struct_carries (p : Program) (strict : Bool) (sim : Bodies p strict TypeResults) (i : Nat) (sd : StructDecl)
    (hs : p.structs[i]? = some sd) (ms : List Member) :
    Carries id (checkStruct p strict sd ms) (checkStruct (elabProgram p) strict (elabStruct p sd) ms) := by
  have n : (elabStruct p sd).name = sd.name := rfl
  have fields : (elabStruct p sd).fields = sd.fields := rfl
  have copying : (elabStruct p sd).copying = sd.copying := rfl
  have init : (elabStruct p sd).init.isNone = sd.init.isNone := by simp [elabStruct]
  simp only [checkStruct_eq,orderedMembers_eq,repeatedBefore_eq,n,fields,copying,init,
    checkCopying_eq,rejectedCycle_eq]
  apply seq (f := id) _ (fun _ => same _)
  apply loop
  intro m _ missing
  rw [step_id]
  cases dup : repeatedBefore sd (orderedMembers sd ms) m with
  | some name =>
    simp only [Except.bind, bind, pure, Except.pure]
    intro v ok
    cases ok
  | none =>
    simp only [Except.bind, bind, pure, Except.pure]
    let finish (out : List Rejection) : Except Rejection (ForInStep (List Rejection)) := do
      if m == .init then
        (checkCopying p sd (sd.copying == .implicit)).mapError (⟨sd.name, ·⟩)
      return .yield out
    have paired := sameMember _ _ (member_sim p strict sim i sd hs m) missing finish
    cases head : memberCheck p strict sd (resolvedInOrder p) m <;> cases lowered : memberCheck (elabProgram p) strict (elabStruct p sd) (resolvedInOrder (elabProgram p)) m
    all_goals rw [head, lowered] at paired; exact paired

/-- Elaboration finds the same later function of a name, elaborated. -/
theorem laterDecl_eq (p : Program) (name : Name) :
    laterDecl (elabProgram p) name = (laterDecl p name).map (elabFun p) := by
  simp only [laterDecl, matchingFuns_eq, List.getElem?_map]

/-- A later function of a name is reported the same way under elaboration,
which keeps its parameters and its result. -/
theorem laterDecls_eq (p : Program) (started : List Name) (name : Name) :
    laterDecls (elabProgram p) started name = laterDecls p started name := by
  unfold laterDecls
  rw [laterDecl_eq]
  cases laterDecl p name with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, resolveSignature_eq]
    rfl

theorem types_carry (p : Program) (strict : Bool) (sim : Bodies p strict TypeResults) :
    Carries id (checkTypes p strict) (checkTypes (elabProgram p) strict) := by
  have names : (elabProgram p).structs.map (·.name) = p.structs.map (·.name) := by simp [elabProgram,elabStruct]
  have fs : (elabProgram p).funs = p.funs.map (elabFun p) := rfl
  have ss : (elabProgram p).structs = p.structs.map (elabStruct p) := rfl
  have nameFun fd : (elabFun p fd).name = fd.name := rfl
  have params fd : (elabFun p fd).params = fd.params := rfl
  have result fd : (elabFun p fd).result = fd.result := rfl
  have nameStruct sd : (elabStruct p sd).name = sd.name := rfl
  simp only [checkTypes_eq,names,findFun_eq,Option.isSome_map,typeOrder_eq]
  apply seq (same _); intro
  cases dupe : (p.structs.map (·.name)).find? (fun n => (findFun p n).isSome) with
  | some n => intro u h; cases h
  | none =>
    apply finish_sim (r := AccRel p)
    · apply sim_loop
      · exact ⟨rfl,by simp⟩
      · intro d _ a b pair; obtain ⟨rfl,original⟩ := pair
        cases d with
        | func i =>
          cases lookup : p.funs[i]? with
          | none =>
            simp only [fs,List.getElem?_map,lookup,Option.map_none]
            exact sim_pure ⟨rfl,original⟩
          | some fd =>
            simp only [fs,List.getElem?_map,lookup,Option.map_some,nameFun,params,result,
              checkSignature_eq,resolveSignature_eq,laterDecls_eq,lowerAcc]
            by_cases duplicate : a.2.1.contains fd.name = true
            · simp only [duplicate,ite_true]; intro z ok; cases ok
            · simp only [duplicate]
              apply sim_carry (same _); intro
              apply sim_carry (same _); intro
              apply sim_carry (same _); intro started
              by_cases main : (fd.name == "main") = true
              · simp only [main,ite_true]
                apply sim_carry (same _); intro
                split
                next _ =>
                  apply sim_carry (located_carries _ _ _ (sim.funs _ _ lookup)); intro ms
                  apply sim_carry (same _); intro
                  exact sim_pure ⟨rfl,original⟩
                next bad => intro z ok; cases ok
              · simp only [main]
                apply sim_carry (located_carries _ _ _ (sim.funs _ _ lookup)); intro ms
                apply sim_carry (same _); intro
                exact sim_pure ⟨rfl,original⟩
        | struct i ms =>
          cases lookup : p.structs[i]? with
          | none =>
            simp only [ss,List.getElem?_map,lookup,Option.map_none]
            exact sim_pure ⟨rfl,original⟩
          | some sd =>
            simp only [ss,List.getElem?_map,lookup,Option.map_some,nameStruct,List.length_map,resolveStruct_eq,lowerAcc]
            apply sim_carry (same _); intro started
            apply sim_pure
            refine ⟨rfl, ?_⟩
            intro entry membership
            rcases List.mem_cons.mp membership with eq | mem
            · cases eq; exact ⟨i,lookup⟩
            · exact original entry mem
    · intro a b pair; obtain ⟨rfl,original⟩ := pair
      simp only [lowerAcc, ← List.map_reverse, List.forIn_map]
      apply seq (f := id) _ (fun _ => ret _)
      apply loop
      intro entry mem missing
      obtain ⟨sd,ms⟩ := entry
      obtain ⟨i,lookup⟩ := original _ (List.mem_reverse.mp mem)
      apply seq (struct_carries p strict sim i sd lookup ms)
      intro more; exact ret _

end MojoGrimoire.Check.ValidationPreservation
