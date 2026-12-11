import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Check.EnvCases

/-!
Changing function bodies leaves the checker's declaration tables,
parameter and field types, and recursive field resolution intact.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

namespace DeclPreservation

/-- The selected struct is the elaboration of the exact source declaration. -/
theorem findStruct_eq (p : Program) (s : Name) :
    findStruct (elabProgram p) s = (findStruct p s).map (elabStruct p) := by
  simp [findStruct, elabProgram, Function.comp_def, elabStruct]

/-- The selected function and method keep their signatures and declaration order. -/
theorem findFun_eq (p : Program) (f : Name) :
    findFun (elabProgram p) f = (findFun p f).map (elabFun p) := by
  simp [findFun, elabProgram, Function.comp_def, elabFun]

theorem findMethod_eq (p : Program) (sd : StructDecl) (m : Name) :
    findMethod (elabStruct p sd) m = (findMethod sd m).map (elabFun p) := by
  simp [findMethod, elabStruct, Function.comp_def, elabFun]

theorem fieldTy_eq (p : Program) (sd : StructDecl) (f : Name) :
    fieldTy (elabStruct p sd) f = fieldTy sd f := rfl

/-- Both destructor spellings remain available to declaration resolution. -/
theorem declaresDestructor_eq (p : Program) (sd : StructDecl) :
    declaresDestructor (elabStruct p sd) = declaresDestructor sd := by
  simp only [declaresDestructor, findMethod_eq, Option.isSome_map]
  simp [elabStruct]

/-- A type has the same declaration and copy policy throughout lowering. -/
theorem validTy_eq (p : Program) (t : Ty) : validTy (elabProgram p) t = validTy p t := by
  induction t with
  | struct s => simp [validTy, findStruct_eq]
  | list _ ih | array _ _ ih => exact ih
  | int | bool | str | noneType | unknown => rfl

theorem declarableTy_eq (p : Program) (t : Ty) : declarableTy (elabProgram p) t = declarableTy p t := by
  simp [declarableTy, validTy_eq]

/-- A name in a type reports the same error throughout lowering. -/
theorem typeNameError_eq (p : Program) (t : Ty) :
    typeNameError (elabProgram p) t = typeNameError p t :=
  typeNameError_names (elabProgram p) p (by simp [elabProgram, elabStruct]) t

/-- A type that no value may have reports the same error throughout lowering. -/
theorem typeError_eq (p : Program) (t : Ty) : typeError (elabProgram p) t = typeError p t := by
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [typeError, typeNameError_names p (elabProgram p) names.symm]

/-- Rejecting a declared type whose name is no type gives the same result throughout lowering. -/
theorem rejectTypeName_eq (p : Program) (t : Ty) :
    rejectTypeName (elabProgram p) t = rejectTypeName p t := by
  simp only [rejectTypeName, typeNameError_eq]

theorem copyingOf_eq (p : Program) (t : Ty) : copyingOf (elabProgram p) t = copyingOf p t := by
  induction t with
  | struct s => simp [copyingOf, findStruct_eq]; cases findStruct p s <;> rfl
  | list _ ih | array _ _ ih => simp [copyingOf, ih]
  | int | bool | str | noneType | unknown => rfl

/-- A reflected call of an elaborated function swaps the same parameters as
one of the declaration: elaboration changes only its body. -/
theorem elabFun_swap (p : Program) (fd : FunDecl) (reflected : Bool) :
    asCallee (elabFun p fd) reflected = { asCallee fd reflected with body := (elabFun p fd).body } := by
  cases reflected with
  | false => simp [asCallee, elabFun]
  | true => cases h : fd.params with
    | nil => simp [asCallee, elabFun, h]
    | cons a rest => cases rest <;> simp [asCallee, elabFun, h]

/-- A reflected call of an elaborated function has the signature of the
declaration's. -/
theorem reflectedSig_eq (p : Program) (fd : FunDecl) (reflected method : Bool) :
    funSig (asCallee (elabFun p fd) reflected) method = funSig (asCallee fd reflected) method := by
  rw [elabFun_swap]
  exact funSig_body (asCallee fd reflected) (elabFun p fd).body method

/-- Resolving a free function, a fieldwise construction, an explicit
initializer or a method called as a function has the same typed result. -/
theorem callSig_eq (p : Program) (f : Name) : callSig (elabProgram p) f = callSig p f := by
  simp only [callSig, findStruct_eq]
  cases hs : findStruct p f with
  | some sd =>
    cases hi : sd.init <;> simp [elabStruct, hi, elabFun]
  | none =>
    simp only [Option.map_none, findCallee, findFun_eq]
    cases findFun p f with
    | some fd => rfl
    | none =>
      cases calleeMethod f with
      | none => rfl
      | some name =>
        obtain ⟨s, m, reflected⟩ := name
        simp only [findStruct_eq]
        cases hs₂ : findStruct p s with
        | none => simp [hs₂]
        | some sd =>
          cases hm : findMethod sd m with
          | none => simp [hs₂, findMethod_eq, hm]
          | some fd => simp [hs₂, findMethod_eq, hm, reflectedSig_eq]

/-- Method lookup preserves overload selection, `copy`, and the reported
error when the receiver type, field or method is unavailable. -/
theorem methodSig_eq (p : Program) (t : Ty) (m : Name) (n : Nat) :
    methodSig (elabProgram p) t m n = methodSig p t m n := by
  cases t with
  | int | bool | str | noneType | unknown | array _ _ => rfl
  | list u => simp only [methodSig, copyingOf_eq]
  | struct s =>
    simp only [methodSig, findStruct_eq]
    cases findStruct p s with
    | none => rfl
    | some sd =>
      simp only [Option.map_some, findMethod_eq, fieldTy_eq, copyingOf_eq]
      cases findMethod sd m <;> rfl

/-- The checker and elaborator defer exactly the same struct getters. -/
theorem lateGetter_eq (p : Program) (f : Name) : lateGetter (elabProgram p) f = lateGetter p f := by
  unfold lateGetter
  split
  · simp [findStruct_eq, Option.any_map, findMethod_eq]
  · rfl

/-- Field edges and their bounded reachability search are invariant,
including the result when the supplied search fuel runs out. -/
theorem successors_eq (p : Program) (edge : Ty → Bool) (x : Name) :
    successors (elabProgram p) edge x = successors p edge x := by
  simp only [successors, findStruct_eq]
  cases findStruct p x <;> rfl

theorem reach_eq (p : Program) (edge : Ty → Bool) (n : Nat) (seen frontier : List Name) :
    reach (elabProgram p) edge n seen frontier = reach p edge n seen frontier := by
  induction n generalizing seen frontier with
  | zero => cases frontier <;> rfl
  | succ n ih =>
    have hs : successors (elabProgram p) edge = successors p edge := funext (successors_eq p edge)
    cases frontier <;> simp [reach, hs, ih]

theorem rejectedCycle_eq (p : Program) (s : Name) (t : Ty) :
    rejectedCycle (elabProgram p) s t = rejectedCycle p s t := by
  have length_eq : (elabProgram p).structs.length = p.structs.length := by simp [elabProgram]
  simp [rejectedCycle, length_eq, reach_eq]

/-- The fieldwise initializer diagnostic considers the same parameter
shapes of the active initializer and every replaced initializer. -/
theorem repeatedFieldwise_eq (p : Program) (s : StructDecl) :
    repeatedFieldwise (elabStruct p s) = repeatedFieldwise s := by
  have hs : repeatsFieldwise (elabStruct p s) = repeatsFieldwise s := by
    funext fd
    simp only [repeatsFieldwise]
    rfl
  have hf (fd : FunDecl) : repeatsFieldwise s (elabFun p fd) = repeatsFieldwise s fd := by rfl
  simp only [repeatedFieldwise, hs, List.any_append]
  change (_ && (_ || (s.init.map (elabFun p)).toList.any _)) = _
  cases s.init <;> simp [hf, elabStruct]

/-- Source and lowered function declarations produce exactly the same signature verdict. -/
theorem checkSignature_eq (p : Program) (fd : FunDecl) :
    checkSignature (elabProgram p) (elabFun p fd) = checkSignature p fd := by
  simp only [checkSignature, elabFun, validTy_eq, typeError_eq]

/-- Elaboration keeps the name of a function, and so the check of it. -/
theorem checkFunctionName_eq (p : Program) (fd : FunDecl) :
    checkFunctionName (elabFun p fd) = checkFunctionName fd := rfl

/-- The signature check does not read a body, which is all elaboration
changes. -/
theorem checkSignature_prog_eq (p : Program) (fd : FunDecl) :
    checkSignature (elabProgram p) fd = checkSignature p fd := by
  simp only [checkSignature, validTy_eq, typeError_eq]

theorem checkInitShape_elabFun (p : Program) (s : Name) (fd : FunDecl) :
    checkInitShape s (elabFun p fd) = checkInitShape s fd := rfl

/-- Two loops over a list agree when their bodies do, at every state. -/
theorem forIn_prog_eq (p : Program) (s : Name) (fds : List FunDecl) (init : Unit) :
    (forIn fds init fun fd __s => do
        checkInitShape s fd
        checkSignature (elabProgram p) fd
        pure (ForInStep.yield PUnit.unit)) =
    (forIn fds init fun fd __s => do
        checkInitShape s fd
        checkSignature p fd
        pure (ForInStep.yield PUnit.unit)) := by
  induction fds generalizing init with
  | nil => rfl
  | cons fd rest _ => simp only [List.forIn_cons, checkSignature_prog_eq]

/-- The loop over elaborated declarations checks the same, since elaboration
keeps parameters and results and only changes bodies. -/
theorem forIn_map_elab (p : Program) (s : Name) (fds : List FunDecl) (init : Unit) :
    (forIn (fds.map (elabFun p)) init fun fd __s => do
        checkInitShape s fd
        checkSignature (elabProgram p) fd
        pure (ForInStep.yield PUnit.unit)) =
    (forIn fds init fun fd __s => do
        checkInitShape s fd
        checkSignature p fd
        pure (ForInStep.yield PUnit.unit)) := by
  induction fds generalizing init with
  | nil => rfl
  | cons fd rest ih =>
    simp only [List.map_cons, List.forIn_cons, checkInitShape_elabFun, checkSignature_eq, ih]

theorem checkInitList_prog_eq (p : Program) (s : Name) (fds : List FunDecl) :
    checkInitList (elabProgram p) s fds = checkInitList p s fds := by
  unfold checkInitList
  rw [forIn_prog_eq p s (fds.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__") ()]

theorem checkInitList_elabFun (p : Program) (s : Name) (fds : List FunDecl) :
    checkInitList (elabProgram p) s (fds.map (elabFun p)) = checkInitList p s fds := by
  unfold checkInitList
  -- Elaborating a declaration keeps its name, so the loop drops the same
  -- destructor declarations on both sides.
  have hfilter : ((fds.map (elabFun p)).filter fun fd =>
      fd.name != "__deinit__" && fd.name != "__del__") =
      (fds.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__").map (elabFun p) := by
    induction fds with
    | nil => rfl
    | cons fd rest ih =>
      simp only [List.map_cons, List.filter_cons]
      cases h : fd.name != "__deinit__" && fd.name != "__del__" <;>
        simp [elabFun, h, ih]
  rw [hfilter, forIn_map_elab p s (fds.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__") ()]

/-- The initializers of a struct keep their names, parameters and results
under elaboration, which changes only their bodies, so their signature and
shape checks agree. -/
theorem checkInitDecls_eq (p : Program) (sd : StructDecl) :
    checkInitDecls (elabProgram p) (elabStruct p sd) = checkInitDecls p sd := by
  unfold checkInitDecls elabStruct
  have hlist : (Option.map (elabFun p) sd.init).toList = sd.init.toList.map (elabFun p) := by
    cases sd.init <;> rfl
  rw [checkInitList_prog_eq, hlist, checkInitList_elabFun]

/-- A struct keeps its fields and copying under elaboration, so the clash of
a field named `copy` agrees. -/
theorem checkCopyField_eq (p : Program) (sd : StructDecl) :
    checkCopyField (elabStruct p sd) = checkCopyField sd := rfl

/-- A struct keeps its fields and the names of its methods under
elaboration, so the checks of their names agree. -/
theorem checkFieldNames_eq (p : Program) (sd : StructDecl) :
    checkFieldNames (elabStruct p sd) = checkFieldNames sd := by
  simp [checkFieldNames, elabStruct, elabFun, fieldTy, List.forIn_map]
  rfl

/-- A type is used by value in the elaborated program when it is in the
source. -/
theorem byValueIn_eq (p : Program) (t : Ty) : byValueIn (elabProgram p) t = byValueIn p t := by
  simp only [byValueIn, findStruct_eq]
  split
  · cases findStruct p _ <;> rfl
  · rfl

/-- A struct keeps its conformance, its fields and the names of its methods
and destructor declarations under elaboration, so the rule against a
destructor on a `TrivialRegisterPassable` struct agrees. -/
theorem checkTrivialDestructor_eq (p : Program) (sd : StructDecl) :
    checkTrivialDestructor (elabStruct p sd) = checkTrivialDestructor sd := by
  simp only [checkTrivialDestructor, declaresDestructor_eq, checkFieldNames_eq]
  rfl

/-- A type is used by value in the elaborated program when it is in the
source, so a `TrivialRegisterPassable` struct's misfit field agrees. -/
theorem trivialMisfit_eq (p : Program) (sd : StructDecl) :
    trivialMisfit (elabProgram p) (elabStruct p sd) = trivialMisfit p sd := by
  simp only [trivialMisfit, byValueIn_eq]
  rfl

/-- Complete metadata and its default fallback both retain every declaration
in the same order, including a hand-built malformed order (#458). -/
theorem completeMembers_eq (p : Program) (sd : StructDecl) (ms : List Member) :
    (elabStruct p sd).completeMembers ms = sd.completeMembers ms := by
  simp [StructDecl.completeMembers, elabStruct]

theorem defaultMembers_eq (p : Program) (sd : StructDecl) :
    (elabStruct p sd).defaultMembers = sd.defaultMembers := by
  simp [StructDecl.defaultMembers, elabStruct, Option.map_map, Function.comp_def]

theorem completeOrder_eq (p : Program) : (elabProgram p).completeOrder = p.completeOrder := by
  have visit (d : Decl) : (match d with
      | .func _ => true
      | .struct i ms => (p.structs.map (elabStruct p)).toArray[i]?.any (fun (sd : StructDecl) => sd.completeMembers ms)) =
      (match d with | .func _ => true | .struct i ms => p.structs.toArray[i]?.any (fun (sd : StructDecl) => sd.completeMembers ms)) := by
    cases d with
    | func _ => rfl
    | struct i ms => simp [Option.any_map, completeMembers_eq]
  simp only [Program.completeOrder, elabProgram, List.length_map, List.size_toArray]
  congr 2
  funext d
  exact visit d

theorem declOrder_eq (p : Program) : (elabProgram p).declOrder = p.declOrder := by
  have order_eq : (elabProgram p).order = p.order := rfl
  simp only [Program.declOrder, completeOrder_eq, order_eq]
  split
  · rfl
  · simp [elabProgram, List.zip_map_right, Function.comp_def, defaultMembers_eq]

/-- A predicate on declarations that elaboration leaves alone filters a
mapped list as it filters the list itself. -/
theorem map_filter_elabFun (p : Program) (q : FunDecl → Bool)
    (h : ∀ fd, q (elabFun p fd) = q fd) :
    ∀ fs : List FunDecl,
      List.map initSignature (List.filter q (List.map (elabFun p) fs)) =
        List.map initSignature (List.filter q fs)
  | [] => rfl
  | fd :: fs => by
    simp only [List.map_cons, List.filter_cons]
    rw [h fd]
    by_cases hq : q fd = true
    · simp only [hq, ite_true, List.map_cons]
      rw [map_filter_elabFun p q h fs]
      rfl
    · simp only [hq, Bool.false_eq_true, ite_false]
      exact map_filter_elabFun p q h fs

/-- Elaborating a struct keeps the verdict on its repeated initializers:
elaboration changes the body of the active initializer, not its
parameters, and leaves the replaced ones as they are. -/
theorem repeatedInit_eq (p : Program) (sd : StructDecl) :
    repeatedInit (elabProgram p) (elabStruct p sd) = repeatedInit p sd := by
  simp only [repeatedInit, elabStruct, Option.toList_map, List.filter_append, List.map_append,
    checkSignature_prog_eq]
  rw [map_filter_elabFun p]
  intro fd
  rfl

/-- The type, name and duplication checks on the fields and methods of a struct agree. -/
theorem checkFieldDecls_eq (p : Program) (sd : StructDecl) :
    checkFieldDecls (elabProgram p) (elabStruct p sd) = checkFieldDecls p sd := by
  have h := repeatedInit_eq p sd
  simp only [checkFieldDecls, checkFieldNames_eq]
  rw [h]
  simp [elabStruct, validTy_eq, typeError_eq]
  rfl

/-- Both the ordinary and cycle-checking copy initializers give the same result. -/
theorem checkCopying_eq (p : Program) (sd : StructDecl) (cycles : Bool) :
    checkCopying (elabProgram p) (elabStruct p sd) cycles = checkCopying p sd cycles := by
  simp only [checkCopying, elabStruct, copyingOf_eq, rejectedCycle_eq]

/-- A struct declares as many `__del__` methods under elaboration. -/
theorem delCount_eq (p : Program) (sd : StructDecl) :
    ((elabStruct p sd).methods.filter (·.name == "__del__")).length =
      (sd.methods.filter (·.name == "__del__")).length := by
  simp only [elabStruct]
  induction sd.methods with
  | nil => rfl
  | cons fd rest ih =>
    have name : (elabFun p fd).name = fd.name := rfl
    simp only [List.map_cons, name, List.filter_cons]
    split <;> simp [ih]

/-- Recursive struct resolution preserves the full verdict, including its
located error or its ordered list of started declarations, at every fuel. -/
theorem resolveStruct_eq (p : Program) (fuel : Nat) (stack started : List Name) (s : Name) :
    resolveStruct (elabProgram p) fuel stack started s = resolveStruct p fuel stack started s := by
  induction fuel generalizing stack started s with
  | zero => rfl
  | succ fuel ih =>
    simp only [resolveStruct, findStruct_eq]
    cases findStruct p s with
    | none => rfl
    | some sd =>
      simp only [Option.map_some, checkFieldDecls_eq, delCount_eq, checkInitDecls_eq, checkCopyField_eq,
        checkTrivialDestructor_eq, trivialMisfit_eq, repeatedFieldwise_eq, declaresDestructor_eq, ih, rejectedCycle_eq]
      rfl

/-- Resolving the struct that a signature reaches gives the same verdict
and the same resolved structs under elaboration. -/
theorem resolveReached_eq (p : Program) (started : List Name) (o : Option Name) :
    resolveReached (elabProgram p) started o = resolveReached p started o := by
  cases o with
  | none => rfl
  | some v =>
    simp only [resolveReached, resolveStruct_eq]
    simp only [elabProgram, List.length_map]

/-- Checking the conformances of the structs a signature names gives the
same verdict under elaboration. -/
theorem resolveConformances_eq (p : Program) (ss : List Name) :
    resolveConformances (elabProgram p) ss = resolveConformances p ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [resolveConformances, findStruct_eq, ih]
    cases findStruct p s <;> rfl

/-- Resolving the structs that a list of parameters reaches gives the same
verdict and the same resolved structs under elaboration. -/
theorem resolveParams_eq (p : Program) (who : Name) (seen started : List Name) (qs : List Param) :
    resolveParams (elabProgram p) who seen started qs = resolveParams p who seen started qs := by
  induction qs generalizing seen started with
  | nil => rfl
  | cons q qs ih =>
    simp only [resolveParams, validTy_eq, typeError_eq, resolveConformances_eq, resolveReached_eq, ih]

/-- A free function's signature resolves the same structs under elaboration. -/
theorem resolveSignature_eq (p : Program) (started : List Name) (fd : FunDecl) :
    resolveSignature (elabProgram p) started (elabFun p fd) = resolveSignature p started fd := by
  simp only [resolveSignature, elabFun, resolveParams_eq, validTy_eq, typeError_eq,
    resolveConformances_eq, resolveReached_eq]

end DeclPreservation

end MojoGrimoire.Check
