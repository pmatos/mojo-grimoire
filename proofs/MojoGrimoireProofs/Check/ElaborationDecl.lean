import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Check.TypePhase
import MojoGrimoireProofs.Check.EnvCases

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

/-- Elaboration keeps the parameters of an initializer, and so their checks. -/
theorem initParams_eq (p : Program) (fn : Name) (seen : List Name) (qs : List Param) :
    initParams (elabProgram p) fn seen qs = initParams p fn seen qs := by
  induction qs generalizing seen with
  | nil => rfl
  | cons q qs ih => simp only [initParams, validTy_eq, typeError_eq, ih]

/-- The checks of initializers read their names, parameters, result
types and reference origins. -/
theorem checkInits_congr (p : Program) (s : Name) : ∀ (sigs : List (List (Ty × Conv))) (l l' : List FunDecl),
    l.map (fun fd => (fd.name, fd.params, fd.result, fd.origin)) =
      l'.map (fun fd => (fd.name, fd.params, fd.result, fd.origin)) →
    checkInits (elabProgram p) s sigs l' = checkInits p s sigs l
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | sigs, fd :: l, fd' :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨n, ps, r, o⟩, rest⟩ := h
    have recv : initReceiver s fd' = initReceiver s fd := by simp only [initReceiver, n, ps, r, o]
    have sig : initSignature fd' = initSignature fd := by simp only [initSignature, ps]
    simp only [checkInits, recv, sig, ← n, ← ps, initParams_eq,
      checkInits_congr p s (initSignature fd :: sigs) l l' rest]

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

/-- Elaboration preserves a struct's declared traits, hence the restriction
on origins that applies after all names resolve. -/
theorem registerOrigin_eq (p : Program) (q : Param) :
    registerOrigin (elabProgram p) q = registerOrigin p q := by
  simp only [registerOrigin, byValueIn_eq, findStruct_eq]
  cases q.ty <;> simp
  rename_i s
  cases findStruct p s <;> rfl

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

/-- The initializers of a struct keep their names, parameters, result
types and reference origins under elaboration, so their checks agree. -/
theorem checkInitDecls_eq (p : Program) (sd : StructDecl) :
    checkInitDecls (elabProgram p) (elabStruct p sd) = checkInitDecls p sd := by
  unfold checkInitDecls
  apply checkInits_congr
  have init : (elabStruct p sd).init = sd.init.map (elabFun p) := rfl
  have rep : (elabStruct p sd).replacedInits = sd.replacedInits := rfl
  rw [init, rep]
  cases sd.init with
  | none => rfl
  | some fd =>
    have nm : (elabFun p fd).name = fd.name := rfl
    simp only [Option.map_some, Option.toList_some, List.filter_append, List.map_append,
      List.filter_cons, List.filter_nil, nm]
    split <;> rfl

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

/-- The checks of a struct's declaration agree under elaboration. -/
theorem checkFieldDecls_eq (p : Program) (sd : StructDecl) :
    checkFieldDecls (elabProgram p) (elabStruct p sd) = checkFieldDecls p sd := by
  have del : checkDelCount (elabStruct p sd) = checkDelCount sd := by
    simp only [checkDelCount, delCount_eq]
  simp only [checkFieldDecls, checkFieldNames_eq, del, checkInitDecls_eq]
  simp [elabStruct, validTy_eq, typeError_eq]
  all_goals rfl

/-- Both the ordinary and cycle-checking copy initializers give the same result. -/
theorem checkCopying_eq (p : Program) (sd : StructDecl) (cycles : Bool) :
    checkCopying (elabProgram p) (elabStruct p sd) cycles = checkCopying p sd cycles := by
  simp only [checkCopying, elabStruct, copyingOf_eq, rejectedCycle_eq]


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
      simp only [Option.map_some, checkFieldDecls_eq, checkCopyField_eq,
        checkTrivialDestructor_eq, trivialMisfit_eq, repeatedFieldwise_eq, declaresDestructor_eq, ih,
        rejectedDependency, rejectedCycle_eq, reach_eq, show (elabProgram p).structs.length =
          p.structs.length from by simp [elabProgram]]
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

/-- Elaboration keeps which declarations are functions, and their names. -/
theorem declFun_eq (p : Program) :
    declFun (elabProgram p).funs.toArray = fun d => (declFun p.funs.toArray d).map (elabFun p) := by
  funext d
  cases d with
  | func i => simp [declFun, elabProgram, List.getElem?_map]
  | struct i ms => rfl

/-- The order by first declaration of a name is unchanged. -/
theorem typeOrder_eq (p : Program) : typeOrder (elabProgram p) = typeOrder p := by
  have names : (elabProgram p).funs.map (·.name) = p.funs.map (·.name) := by
    simp [elabProgram, elabFun]
  simp only [typeOrder, names, declOrder_eq]

/-- Each lookup resolves the same declarations, with elaborated bodies. -/
theorem matchingFuns_eq (p : Program) (keep : Name → Bool) :
    matchingFuns (elabProgram p) keep = (matchingFuns p keep).map (elabFun p) := by
  have ord : (elabProgram p).order = p.order := rfl
  have fs : (elabProgram p).funs = p.funs.map (elabFun p) := rfl
  unfold matchingFuns
  rw [declOrder_eq, declFun_eq, fs, ord]
  simp only [← List.map_filterMap, List.filter_map, Function.comp_def, elabFun, List.length_map]
  rw [apply_ite (List.map (elabFun p))]

/-- A call looks up the same group under elaboration, which keeps
the internal names of the free functions. -/
theorem namedFuns_eq (p : Program) (f : Name) :
    namedFuns (elabProgram p) f = (namedFuns p f).map (elabFun p) := by
  have names (n : Name) :
      (elabProgram p).funs.any (·.name == n) = p.funs.any (·.name == n) := by
    simp [elabProgram, elabFun, Function.comp_def]
  simp only [namedFuns, names, matchingFuns_eq, findFun_eq, Option.toList_map]
  rw [apply_ite (List.map (elabFun p))]

end DeclPreservation

end MojoGrimoire.Check
