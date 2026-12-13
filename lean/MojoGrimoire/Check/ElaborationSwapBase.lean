import MojoGrimoire.Check.ElaborationStorage
import MojoGrimoire.Check.Fit
import MojoGrimoire.Check.EnvCases

/-!
The checker reads a program's declarations, never its bodies, when it
decides whether a value is used by value, locates an operand, records
what an argument changes, or checks the
literal and `range` forms of a list. So each of these actions is the same
action under the elaborated program as under the source program, on every
state, with the same errors (#38).
-/

namespace MojoGrimoire.Check.SwapPreservation

open MojoGrimoire.Core MojoGrimoire.Elab DeclPreservation StoragePreservation

theorem passedByValue_eq (p : Program) (prm : Param) :
    passedByValue (elabProgram p) prm = passedByValue p prm := by
  simp only [passedByValue, byValueIn_eq]

theorem builtinName_eq (p : Program) (x : Name) : builtinName (elabProgram p) x = builtinName p x := by
  simp only [builtinName, findStruct_eq, findFun_eq, Option.isNone_map]

theorem builtinRange_eq (p : Program) (f : Name) : builtinRange (elabProgram p) f = builtinRange p f := by
  simp only [builtinRange, builtinName_eq]

theorem intIndexed_eq (p : Program) (q : Place) : intIndexed (elabProgram p) q = intIndexed p q := by
  simp only [intIndexed, shapeOf_eq]

theorem intElem_eq (p : Program) (q : Place) : intElem (elabProgram p) q = intElem p q := by
  simp only [intElem, placeTy_eq]

theorem intElemBool_eq (p : Program) (q : Place) : intElemBool (elabProgram p) q = intElemBool p q := by
  simp only [intElemBool, intElem_eq]

theorem requireImplicitCopy_eq (p : Program) (t : Ty) :
    requireImplicitCopy (elabProgram p) t = requireImplicitCopy p t := by
  simp only [requireImplicitCopy, copyingOf_eq]

theorem requireCopyable_eq (p : Program) (t : Ty) :
    requireCopyable (elabProgram p) t = requireCopyable p t := by
  simp only [requireCopyable, copyingOf_eq]

theorem usePlace_eq (p : Program) (asRef : Bool) (q : Place) :
    usePlace (elabProgram p) asRef q = usePlace p asRef q := by
  simp only [usePlace, StoragePreservation.readPlace_eq, StoragePreservation.copyPlace_eq]

theorem requireTransferable_eq (p : Program) (q : Place) :
    requireTransferable (elabProgram p) q = requireTransferable p q := by
  simp only [requireTransferable, placeTy_eq, StoragePreservation.readPlace_eq]

mutual
theorem lateCall_eq (p : Program) : (e : Expr) → lateCall (elabProgram p) e = lateCall p e
  | .call f args => by simp only [lateCall, lateGetter_eq, callSig_eq, lateArgs_eq p]
  | .method q m args => by simp only [lateCall, placeTy_eq, methodSig_eq, lateArgs_eq p]
  | .withDrops e _ _ _ => by simp only [lateCall, lateCall_eq p e]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. | .funRef _ | .callValue .. => by simp only [lateCall]

theorem lateArgs_eq (p : Program) (os : List Name) :
    (ps : List Param) → (es : List Expr) → lateArgs (elabProgram p) os ps es = lateArgs p os ps es
  | _ :: prms, a :: args => by simp only [lateArgs, lateCall_eq p a, lateArgs_eq p os prms args]
  | [], _ | _ :: _, [] => by simp only [lateArgs]
end

mutual
theorem locOfAs_eq (p : Program) (strict : Bool) (mutableOf : Place → CheckM Bool) :
    (e : Expr) → locOfAs (elabProgram p) strict e mutableOf = locOfAs p strict e mutableOf
  | .call f args => by simp only [locOfAs, callSig_eq, originsOf_eq p strict]
  | .method q m args => by simp only [locOfAs, placeTy_eq, methodSig_eq, originsOf_eq p strict]
  | .withDrops e _ _ _ => by simp only [locOfAs, locOfAs_eq p strict mutableOf e]
  | .place _ | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. | .funRef _ | .callValue .. => by simp only [locOfAs]

theorem originsOf_eq (p : Program) (strict : Bool) (os : List Name) :
    (ps : List Param) → (es : List Expr) → (mutableOf : Place → CheckM Bool) →
      originsOf (elabProgram p) strict os ps es mutableOf = originsOf p strict os ps es mutableOf
  | _ :: prms, a :: args, mutableOf => by
    simp only [originsOf, originsOf_eq p strict os prms args mutableOf, locOfAs_eq p strict mutableOf a,
      intElemBool_eq]
  | [], _, _ | _ :: _, [], _ => by simp only [originsOf]
end

theorem locOf_eq (p : Program) (e : Expr) : locOf (elabProgram p) e = locOf p e := by
  simp only [locOf, locOfAs_eq]

mutual
theorem tempOrigin_eq (p : Program) (direct : Bool) :
    (e : Expr) → tempOrigin (elabProgram p) direct e = tempOrigin p direct e
  | .call f args => by simp only [tempOrigin, callSig_eq, tempArgs_eq p direct]
  | .method q m args => by simp only [tempOrigin, placeTy_eq, methodSig_eq, tempArgs_eq p direct]
  | .withDrops e _ _ _ => by simp only [tempOrigin, tempOrigin_eq p direct e]
  | .place _ => by simp only [tempOrigin, intElemBool_eq]
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .unary .. | .binary ..
  | .list .. | .listInit .. | .temp .. | .funRef _ | .callValue .. => by simp only [tempOrigin]

theorem tempArgs_eq (p : Program) (direct : Bool) (os : List Name) :
    (ps : List Param) → (es : List Expr) →
      tempArgs (elabProgram p) direct os ps es = tempArgs p direct os ps es
  | _ :: prms, a :: args => by
    simp only [tempArgs, tempOrigin_eq p direct a, tempArgs_eq p direct os prms args]
  | [], _ | _ :: _, [] => by simp only [tempArgs]
end

theorem possibleLocation_eq (p : Program) (e : Expr) :
    possibleLocation (elabProgram p) e = possibleLocation p e := by
  simp only [possibleLocation, locOfAs_eq]

theorem placeShape_eq (p : Program) : placeShape (elabProgram p) = placeShape p := by
  funext q
  simp only [placeShape, shapeOf_eq]

theorem passedPlace_eq (p : Program) (c : Conv) (q : Place) :
    passedPlace (elabProgram p) c q = passedPlace p c q := by
  simp only [passedPlace, placeShape_eq]

theorem locationArgs_eq (p : Program) :
    (ps : List Param) → (es : List Expr) → locationArgs (elabProgram p) ps es = locationArgs p ps es
  | _ :: prms, a :: args => by
    simp only [locationArgs, locationArgs_eq p prms args, possibleLocation_eq, placeShape_eq,
      passedPlace_eq, passedByValue_eq, intElemBool_eq]
  | [], _ | _ :: _, [] => by simp only [locationArgs]

theorem changePlace_eq (p : Program) (q : Place) : changePlace (elabProgram p) q = changePlace p q := by
  simp only [changePlace, recordChange_eq]

theorem changedArgs_eq (p : Program) :
    (ps : List Param) → (es : List Expr) → changedArgs (elabProgram p) ps es = changedArgs p ps es
  | _ :: prms, a :: args => by
    simp only [changedArgs, changedArgs_eq p prms args, possibleLocation_eq]
  | [], _ | _ :: _, [] => by simp only [changedArgs]

theorem locsOf_eq (p : Program) (e : Expr) : locsOf (elabProgram p) e = locsOf p e := by
  simp only [locsOf, locOf_eq]

theorem recheckLocs_eq (p : Program) (ls : List (List Place × Nat)) :
    recheckLocs (elabProgram p) ls = recheckLocs p ls := by
  simp only [recheckLocs, StoragePreservation.readPlace_eq, StoragePreservation.requireUnchanged_eq]

mutual
theorem lateLocs_eq (p : Program) : (e : Expr) → lateLocs (elabProgram p) e = lateLocs p e
  | .call f args => by simp only [lateLocs, lateGetter_eq, lateLocsList_eq p args, locsOf_eq]
  | .withDrops (.call f args) _ _ _ => by
    simp only [lateLocs, lateGetter_eq, lateLocsList_eq p args, locsOf_eq]
  | .place _ => by simp only [lateLocs]
  | .withDrops (.int _) .. | .withDrops (.bool _) .. | .withDrops (.str _) ..
  | .withDrops (.place _) .. | .withDrops (.transfer _) .. | .withDrops (.copy _) ..
  | .withDrops (.method ..) .. | .withDrops (.unary ..) .. | .withDrops (.binary ..) ..
  | .withDrops (.list ..) .. | .withDrops (.listInit ..) .. | .withDrops (.withDrops ..) ..
  | .withDrops (.temp ..) .. | .withDrops (.funRef _) .. | .withDrops (.callValue ..) ..
  | .int _ | .bool _ | .str _ | .transfer _ | .copy _ | .method ..
  | .unary .. | .binary .. | .list .. | .listInit .. | .temp .. | .funRef _ | .callValue .. => by
    simp only [lateLocs, locsOf_eq]

theorem lateLocsList_eq (p : Program) : (es : List Expr) → lateLocsList (elabProgram p) es = lateLocsList p es
  | [] => by simp only [lateLocsList]
  | e :: es => by simp only [lateLocsList, lateLocs_eq p e, lateLocsList_eq p es]
end

theorem nestedLocs_eq (p : Program) (e : Expr) : nestedLocs (elabProgram p) e = nestedLocs p e := by
  unfold nestedLocs; split <;> simp only [lateLocs_eq]

mutual
theorem elemLocs_eq (p : Program) : (e : Expr) → elemLocs (elabProgram p) e = elemLocs p e
  | .list _ es => by simp only [elemLocs, elemLocsList_eq p es]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .call .. | .method ..
  | .unary .. | .binary .. | .listInit .. | .withDrops .. | .temp .. | .funRef _ | .callValue .. => by
    simp only [elemLocs, nestedLocs_eq]

theorem elemLocsList_eq (p : Program) :
    (es : List Expr) → elemLocsList (elabProgram p) es = elemLocsList p es
  | [] => by simp only [elemLocsList]
  | e :: es => by simp only [elemLocsList, elemLocs_eq p e, elemLocsList_eq p es]
end

theorem literalLocs_eq (p : Program) (e : Expr) : literalLocs (elabProgram p) e = literalLocs p e := by
  have same : elemLocs (elabProgram p) = elemLocs p := funext (elemLocs_eq p)
  unfold literalLocs; split <;> simp only [same]

theorem recheckPlaces_eq (p : Program) (es : List Expr) (ks : List Nat) :
    recheckPlaces (elabProgram p) es ks = recheckPlaces p es ks := by
  simp only [recheckPlaces, lateLocs_eq, recheckLocs_eq]

theorem recheckLiterals_eq (p : Program) :
    (es : List Expr) → (ks : List Nat) → recheckLiterals (elabProgram p) es ks = recheckLiterals p es ks
  | e :: es, k :: ks => by
    simp only [recheckLiterals, literalLocs_eq, StoragePreservation.readPlace_eq, StoragePreservation.requireUnchanged_eq, recheckLiterals_eq p es ks]
  | [], _ | _ :: _, [] => by simp only [recheckLiterals]

theorem recheckArgs_eq (p : Program) (args : List Expr) (ls : List (List Place × Nat)) :
    recheckArgs (elabProgram p) args ls = recheckArgs p args ls := by
  simp only [recheckArgs, recheckLocs_eq, recheckLiterals_eq]

theorem firstElemLocs_eq (p : Program) (e : Expr) : firstElemLocs (elabProgram p) e = firstElemLocs p e := by
  unfold firstElemLocs; split <;> simp only [lateGetter_eq, lateLocsList_eq]

theorem notPlaceError_eq (p : Program) (fit : Fit) (callee : Name) (e : Expr) :
    notPlaceError (elabProgram p) fit callee e = notPlaceError p fit callee e := by
  simp only [notPlaceError, lateGetter_eq]

theorem literalElem_eq (p : Program) (fit : Fit) (t : Ty) (n : Nat) :
    literalElem (elabProgram p) fit t n = literalElem p fit t n := by
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [literalElem, declarableTy_eq, typeError_names _ _ names]

theorem iterableFits_eq (p : Program) (u t : Ty) : iterableFits (elabProgram p) u t = iterableFits p u t := by
  simp only [iterableFits, copyingOf_eq]

theorem iterableLiteralTy_eq (p : Program) (u : Ty) (ts : List (Ty × List Place × Nat)) :
    iterableLiteralTy (elabProgram p) u ts = iterableLiteralTy p u ts := by
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [iterableLiteralTy, declarableTy_eq, typeError_names _ _ names, recheckLocs_eq]

mutual
theorem holdsStrOrRange_eq (p : Program) : (e : Expr) → holdsStrOrRange (elabProgram p) e = holdsStrOrRange p e
  | .call f _ => by simp only [holdsStrOrRange, builtinRange_eq]
  | .list _ es => by simp only [holdsStrOrRange, holdsStrOrRangeList_eq p es]
  | .unary _ a => by simp only [holdsStrOrRange, holdsStrOrRange_eq p a]
  | .binary _ a b => by simp only [holdsStrOrRange, holdsStrOrRange_eq p a, holdsStrOrRange_eq p b]
  | .withDrops e .. => by simp only [holdsStrOrRange, holdsStrOrRange_eq p e]
  | .str _ | .int _ | .bool _ | .place _ | .transfer _ | .copy _ | .method .. | .listInit ..
  | .temp .. | .funRef _ | .callValue .. => by simp only [holdsStrOrRange]

theorem holdsStrOrRangeList_eq (p : Program) :
    (es : List Expr) → holdsStrOrRangeList (elabProgram p) es = holdsStrOrRangeList p es
  | [] => by simp only [holdsStrOrRangeList]
  | e :: es => by simp only [holdsStrOrRangeList, holdsStrOrRange_eq p e, holdsStrOrRangeList_eq p es]
end

theorem rangeList_eq (p : Program) (u : Ty) (n : Nat) (typing : CheckM (Bool × Bool)) (reading : CheckM RangeArgs) :
    rangeList (elabProgram p) u n typing reading = rangeList p u n typing reading := by
  simp only [rangeList, recheckLocs_eq]

theorem rejectIntLiteral_eq (p : Program) (fit : Fit) (misfit : CheckM (Option Ty))
    (reads : CheckM (List (List Place × Nat))) :
    rejectIntLiteral (elabProgram p) fit misfit reads = rejectIntLiteral p fit misfit reads := by
  simp only [rejectIntLiteral, recheckLocs_eq]

theorem originNames_eq (p : Program) (fd : FunDecl) (t : Thunk Bool) (os : List Name) :
    originNames (elabProgram p) (elabFun p fd) t os = originNames p fd t os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have params : (elabFun p fd).params = fd.params := rfl
    have name : (elabFun p fd).name = fd.name := rfl
    simp only [originNames, params, name, byValueIn_eq, ih]

theorem registerOrigins_eq (p : Program) (fd : FunDecl) (t : Thunk Bool) (os : List Name) :
    registerOrigins (elabProgram p) (elabFun p fd) t os = registerOrigins p fd t os := by
  have params : (elabFun p fd).params = fd.params := rfl
  have name : (elabFun p fd).name = fd.name := rfl
  simp only [registerOrigins, params, name, registerOrigin_eq]

theorem methodSignature_eq (p : Program) (s : Name) (fd : FunDecl) (t : Thunk Bool) :
    methodSignature (elabProgram p) s (elabFun p fd) t = methodSignature p s fd t := by
  have shape : checkMethodShape s (elabFun p fd) = checkMethodShape s fd := rfl
  have op : operatorMisfit (elabFun p fd) = operatorMisfit fd := rfl
  have os : (elabFun p fd).origin = fd.origin := rfl
  simp only [methodSignature, checkSignature_eq, originNames_eq, registerOrigins_eq, os, shape, op]

/-- The declarations resolve the same structs in their order under the
declarations of the explicit form, which keep every signature and every
struct's fields. -/
theorem resolvedFrom_eq (p : Program) (ds : List Decl) (started : List Name) :
    resolvedFrom (elabProgram p) ds started = resolvedFrom p ds started := by
  induction ds generalizing started with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | func i =>
      have hf : (elabProgram p).funs[i]? = p.funs[i]?.map (elabFun p) := by simp [elabProgram]
      simp only [resolvedFrom, hf]
      cases p.funs[i]? with
      | none => simp only [Option.map_none, ih]
      | some fd => simp only [Option.map_some, resolveSignature_eq, ih]
    | struct i ms =>
      have hs : (elabProgram p).structs[i]? = p.structs[i]?.map (elabStruct p) := by simp [elabProgram]
      simp only [resolvedFrom, hs]
      cases p.structs[i]? with
      | none => simp only [Option.map_none, ih]
      | some sd =>
        have name : (elabStruct p sd).name = sd.name := rfl
        simp only [Option.map_some, name, resolveReached_eq, ih]

theorem resolvedInOrder_eq (p : Program) : resolvedInOrder (elabProgram p) = resolvedInOrder p := by
  simp only [resolvedInOrder, declOrder_eq, resolvedFrom_eq]

theorem methodResolution_eq (p : Program) (r : List Name) (s : Name) (fd : FunDecl) :
    methodResolution (elabProgram p) r s (elabFun p fd) = methodResolution p r s fd := by
  have len : (elabProgram p).structs.length = p.structs.length := by simp [elabProgram]
  have other : malformedRepeat (elabProgram p) s (elabFun p fd).name =
      (malformedRepeat p s fd.name).map (elabFun p) := by
    have name (f : FunDecl) : (elabFun p f).name = f.name := rfl
    have op (f : FunDecl) : operatorMisfit (elabFun p f) = operatorMisfit f := rfl
    simp only [malformedRepeat, name, findStruct_eq]
    split
    · rfl
    cases findStruct p s with
    | none => rfl
    | some sd =>
      have methods : (elabStruct p sd).methods = sd.methods.map (elabFun p) := rfl
      simp only [Option.map_some, Option.bind_some, methods, List.filter_map,
        Function.comp_def, name, List.getElem?_map, Option.filter_map, op]
  simp only [methodResolution, resolveStruct_eq, len, methodSignature_eq, other]
  cases malformedRepeat p s fd.name <;> simp only [Option.map_none, Option.map_some,
    methodSignature_eq]

theorem funResolution_eq (p : Program) (r : List Name) (fd : FunDecl) :
    funResolution (elabProgram p) r (elabFun p fd) = funResolution p r fd := by
  have outs : checkOuts (elabFun p fd).name (elabFun p fd).params = checkOuts fd.name fd.params := rfl
  have conv : checkConventions (elabFun p fd).name (elabFun p fd).params =
      checkConventions fd.name fd.params := rfl
  have os : (elabFun p fd).origin = fd.origin := rfl
  simp only [funResolution, checkFunctionName_eq, outs, resolveSignature_eq, conv,
    checkSignature_eq, originNames_eq, registerOrigins_eq, os]

/-- The resolution of a callee, a free function or a method that an
operator or a subscript calls, is the same under the declarations of the
explicit form, which keep every signature and every struct. -/
theorem calleeResolution_eq (p : Program) (r : List Name) (f : Name) :
    calleeResolution (elabProgram p) r f = calleeResolution p r f := by
  unfold calleeResolution
  rw [findStruct_eq, findFun_eq]
  cases findStruct p f with
  | some _ => rfl
  | none =>
    cases hf : findFun p f with
    | some fd => simp only [Option.map_none, Option.isSome_none, Option.map_some, funResolution_eq]
    | none =>
      simp only [Option.map_none, Option.isSome_none]
      cases calleeMethod f with
      | none => rfl
      | some c =>
        obtain ⟨s, m, _⟩ := c
        simp only [findStruct_eq]
        cases findStruct p s with
        | none => rfl
        | some sd =>
          simp only [Option.map_some, Option.bind_some, findMethod_eq]
          cases findMethod sd m with
          | none => rfl
          | some fd => simp only [Option.map_some, methodResolution_eq]

theorem structMisfit_eq (p : Program) (r : List Name) (t : Ty) (m : Name) :
    structMisfit (elabProgram p) r t m = structMisfit p r t m := by
  cases t with
  | struct s =>
    simp only [structMisfit, findStruct_eq]
    cases findStruct p s with
    | none => rfl
    | some sd =>
      simp only [Option.map_some, Option.bind_some, findMethod_eq]
      cases findMethod sd m with
      | none => rfl
      | some fd => simp only [Option.map_some, methodResolution_eq]
  | _ => rfl

theorem resolveCallee_eq (p : Program) (f : Name) (recv : CheckM Unit) :
    resolveCallee (elabProgram p) f recv = resolveCallee p f recv := by
  simp only [resolveCallee, calleeResolution_eq]

theorem lateResolution_eq (p : Program) (r : List Name) (f : Name) :
    lateResolution (elabProgram p) r f = lateResolution p r f := by
  simp only [lateResolution, calleeResolution_eq]

end MojoGrimoire.Check.SwapPreservation
