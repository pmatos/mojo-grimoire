import MojoGrimoire.Check.TypePhase
import MojoGrimoire.Elab.Elaborate

/-!
The type phase's checks of a struct and of a program, restated one case at a
time (ADR-2026-12-04-1042). A proof elsewhere reaches `checkStruct` and
`checkTypes` through these lemmas, and only these lemmas unfold them.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- The type-phase check of a struct visits its members by name, in the
order the names first appear (`orderedMembers`), rejecting a method that
redefines an earlier one of its name there, and then meets a cycle of
fields that no `__init__` meets, and its copy initializer when it declares
no `__init__`, and gives every missing return. -/
theorem checkStruct_eq (prog : Program) (strict : Bool) (sd : StructDecl) (ms : List Member)
    (resolved : List Name) :
    checkStruct prog strict sd ms resolved = (do
      let atStruct (c : Except CheckError Unit) : Except Rejection Unit := c.mapError (⟨sd.name, ·⟩)
      let mut missing : List Rejection := []
      let ordered := orderedMembers sd ms
      for m in ordered do
        atStruct (if suppliedMethod sd m then checkComparable sd else pure ())
        if let some n := repeatedBefore sd ordered m then throw ⟨sd.name, .duplicate n⟩
        if let some (where_, check) := memberCheck prog strict sd resolved m then
          missing := missing ++ (← located where_ (check .type .ends))
        if m == .init then atStruct (checkCopying prog sd (sd.copying == .implicit))
      atStruct do
        for (_, t) in sd.fields do
          if rejectedCycle prog sd.name t then throw (.recursiveStruct sd.name)
      atStruct (checkComparable sd)
      if sd.init.isNone then atStruct (checkCopying prog sd)
      pure missing) := rfl

/-- The type-phase check of a program first rejects a struct of the name of
another struct or of a function, then checks the declarations in their
order, each free function's signature resolved at its place
(`resolveSignature`), the later functions of its name after the first
one's body (`laterDecls`), and last each struct's members (`checkStruct`),
collecting every missing return. -/
theorem checkTypes_eq (prog : Program) (strict : Bool) (resolved : List Name) :
    checkTypes prog strict resolved = (do
      let structs := prog.structs.map (·.name)
      (checkDistinct structs).mapError (⟨"", ·⟩)
      if let some s := structs.find? fun s => (findFun prog s).isSome then
        throw ⟨"", .duplicate s⟩
      let mut missing : List Rejection := []
      let mut seen : List Name := []
      let mut declared : List (StructDecl × List Member) := []
      let mut started : List Name := []
      for d in prog.declOrder do
        match d with
        | .func i =>
          let some fd := prog.funs[i]? | continue
          if seen.contains fd.name then throw ⟨"", .duplicate fd.name⟩
          seen := fd.name :: seen
          (checkFunctionName fd).mapError (⟨fd.name, ·⟩)
          (checkOuts fd.name fd.params).mapError (⟨fd.name, ·⟩)
          started ← resolveSignature prog started fd
          if fd.name == "main" then
            (checkSignature prog fd).mapError (⟨"main", ·⟩)
            unless fd.params.isEmpty && fd.result == .noneType do throw ⟨"main", .noMain⟩
          missing := missing ++ (← located fd.name (checkFun prog strict .type .ends fd resolved))
          laterDecls prog started fd.name
        | .struct i ms =>
          let some sd := prog.structs[i]? | continue
          started ← resolveStruct prog (prog.structs.length + 1) [] started sd.name
          declared := (sd, ms) :: declared
      for (sd, ms) in declared.reverse do
        missing := missing ++ (← checkStruct prog strict sd ms resolved)
      pure missing) := rfl

/-- Elaboration keeps a member's name. -/
theorem memberName_eq (p : Program) (sd : StructDecl) (m : Member) :
    memberName (elabStruct p sd) m = memberName sd m := by
  cases m with
  | field _ => rfl
  | init => rfl
  | deinit => rfl
  | method j =>
    have nameFun (fd : FunDecl) : (elabFun p fd).name = fd.name := rfl
    simp only [memberName, elabStruct, List.getElem?_map, Option.map_map, Function.comp_def,
      nameFun]

/-- A member enters the same name group under elaboration. -/
theorem addGroup_eq (p : Program) (sd : StructDecl) (m : Member)
    (gs : List (Name × List Member)) :
    addGroup (elabStruct p sd) m gs = addGroup sd m gs := by
  simp [addGroup, memberName_eq]

/-- The visited order of a struct's members is the same under
elaboration. -/
theorem orderedMembers_eq (p : Program) (sd : StructDecl) (ms : List Member) :
    orderedMembers (elabStruct p sd) ms = orderedMembers sd ms := by
  have fold (gs : List (Name × List Member)) :
      ms.foldl (fun gs m => addGroup (elabStruct p sd) m gs) gs = ms.foldl (fun gs m => addGroup sd m gs) gs := by
    induction ms generalizing gs with
    | nil => rfl
    | cons m rest ih => simp only [List.foldl_cons, addGroup_eq]
  simp only [orderedMembers, fold]

/-- Whether a method redefines an earlier one of its name is the same under
elaboration. -/
theorem repeatedBefore_eq (p : Program) (sd : StructDecl) (ms : List Member) (m : Member) :
    repeatedBefore (elabStruct p sd) ms m = repeatedBefore sd ms m := by
  cases m with
  | field _ => rfl
  | init => rfl
  | deinit => rfl
  | method j =>
    simp only [repeatedBefore, memberName_eq]
    have get : (elabStruct p sd).methods[j]? = sd.methods[j]?.map (elabFun p) := by
      simp [elabStruct]
    rw [get]
    cases sd.methods[j]? <;> rfl

end MojoGrimoire.Check
