import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoireProofsTest.Soundness.Fragments

/-!
The two reads of an initializer's result. Exercise a bare return inside
control flow, a recursive value return reading the old receiver, and an
incomplete receiver at a reachable exit.
-/

namespace MojoGrimoireTest.Soundness.InitializerCall

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

private def plain : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Empty"⟩], .noneType,
    [.whileLoop (.bool false) [.ifElse (.bool true) [.ret none] [.pass]]], none⟩

example : initReturns plain = plain := initReturns_of_noValueReturn plain (by simp [plain, noValueReturn])

#guard shared (joined "                self.m = self.n + 1\n")
#guard shared (joined "")

#guard shared (replacements "" true)
#guard shared (replacements "")

/-- A copy reads the old receiver. Discharge the expression premise
and prove that the lowered return never reaches the suffix. -/
example {prog : Program} {name : Name} {loc fuel : Nat} {m : Machine} {val : Value}
    (noDeinit : NoDeinit prog) (slot : m.store[loc]? = some val)
    (whole : WholeValue prog (.struct name) val) (suffix : List Stmt) :
    Executes (execBlock prog fuel false (receiverEnv name loc [])
      (initBody [] (.ret (some (.copy (.var "self"))) :: suffix))) m
      (fun _ _ => False) (fun _ => InitializerExit prog name [] loc m.store) := by
  refine execInitializerReturn (ps := []) (by simp) noDeinit (by simp)
    (ParamCells.nil _ _) (by simp) slot (.inr whole) ?_
  intro state same n _
  simp [aliasesSelf, exprReads, placeReads] at same
  have read : ReadOnly (evalExpr prog n (receiverEnv name loc []) (.copy (.var "self"))) state val := by
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      have lookup : (receiverEnv name loc []).lookup "self" =
          some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩ := rfl
      exact ReadOnly.nested 1 ((readVariableRef lookup prog k state).bind
        (readReceiver (by rw [same]; exact slot) whole))
  exact Gives.exec ⟨_, whole, read⟩

private def copyInit : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Box"⟩, ⟨.read, "other", .struct "Box"⟩], .noneType,
    [.ret (some (.copy (.var "other")))], none⟩

private def copyBox : StructDecl :=
  ⟨"Box", [("n", .int)], .explicit, false, some copyInit, none, [], [], false, ["Copyable"]⟩

private def copies : Program :=
  ⟨[copyBox], [⟨"main", [], .noneType, [], none⟩], []⟩

#guard initializerEligible copies copyBox copyInit
#guard !StructFunctions.v1.eligible copies copyBox copyInit
#guard (checkProgram copies).toOption.isSome && (SourceProgram.ofCore? copies).isSome

/-- A direct return of a copy uses the borrowed parameter after the
conditional drop, even when it names a field of an enclosing struct. -/
example (ok : checkProgram copies = .ok ()) (fuel : Nat) :
    SafeInitializerBody copies copyBox copyInit fuel := by
  refine safeInitializerReplacement (params := [⟨.read, "other", .struct "Box"⟩])
    (e := .copy (.var "other")) (tail := []) ok rfl rfl rfl rfl ?_ ?_ ?_
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact .inr rfl
  · intro sd mem
    simp [copies] at mem
    subst sd
    rfl
  intro state env loc val input n _
  obtain ⟨b, hb⟩ := exists_zip_of_mem_left input.cells.length.symm (List.mem_singleton_self _)
  obtain ⟨named, r, w, bound, part, whole, _⟩ := input.cells.cells _ _ hb
  have whole := whole.whole (by simp)
  have unique : ((receiverEnv copyBox.name loc env).map Prod.fst).Nodup := by
    simp [receiverEnv, input.cells.names]
  have lookup := lookup_of_mem unique (List.mem_cons_of_mem _ (List.of_mem_zip hb).2)
  rw [named, bound] at lookup
  have read : ReadOnly (evalExpr copies n (receiverEnv copyBox.name loc env)
      (.copy (.var "other"))) state w := by
    cases n with
    | zero => exact ReadOnly.out _ _
    | succ k =>
      apply ReadOnly.nested 1
      apply (readVariableRef lookup copies k state).bind
      obtain ⟨_, slot, inner⟩ := Option.bind_eq_some_iff.mp part
      unfold readRef readValue
      apply (inspectPart slot inner).bind
      simp only [whole.initialized, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ReadOnly.pure _ _
  exact Gives.exec ⟨_, whole, read⟩

private def loopInit (extra : List Stmt) : FunDecl :=
  {copyInit with
    params := [⟨.out, "self", .struct "Box"⟩, other, repeatLoop, replaceNow]
    body := [
      .whileLoop (.place (.var "repeatLoop")) [
        .ifElse (.place (.var "replaceNow")) [.ret (some (.copy (.var "other")))] [],
        .assign (.field (.var "self") "n") (.int 1),
        .assign (.var "replaceNow") (.bool true)],
      .assign (.field (.var "self") "n") (.int 2)] ++ extra ++ [.ret (some (.copy (.var "self")))]}

private def looping (partialWrite : Bool) : StructDecl :=
  if partialWrite then
    {copyBox with
      fields := [("n", .int), ("m", .int)],
      init := some (loopInit [.assign (.field (.var "self") "m") (.int 3)])}
  else {copyBox with init := some (loopInit [])}

private def loops (partialWrite : Bool) : Program := {copies with structs := [looping partialWrite]}

#guard (checkProgram (loops false)).toOption.isSome && (SourceProgram.ofCore? (loops false)).isSome
#guard match checkProgram (loops true) with
  | .error r => r.error == .partiallyDestroyed "self"
  | .ok _ => false

/-- The block rule supplies the lifetime fact for both replacement
orders. The syntax includes no explicit premise about receiver safety. -/
example (ok : checkProgram (loops false) = .ok ()) (src : (loops false).IsSource) (fuel : Nat) :
    SafeInitializerBody (loops false) (looping false) (loopInit []) fuel := by
  have field : ReceiverField (loops false) (looping false).name (.field (.var "self") "n") .int :=
    ⟨by simp [fieldSteps]; rfl, by simp, by simp [pathTy]; rfl⟩
  refine safeSourceInitializerWrites (params := [other, repeatLoop, replaceNow])
    ⟨loops false, src⟩ ok rfl rfl rfl rfl ?_ ?_ ?_ fuel
  · intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl
  · intro sd mem
    simp [loops] at mem
    subst sd
    rfl
  · exact .loop (.atom (.param (p := repeatLoop) (by simp) rfl))
      (.branch (.atom (.param (p := replaceNow) (by simp) rfl))
        (.copy (.inr (.head _)) .nil) .nil
        (.cons field (.atom (.int 1))
          (.param (p := replaceNow) (by simp) rfl rfl (.atom (.bool true)) .nil)))
      (.cons field (.atom (.int 2)) (.copy (.inl rfl) .nil))

private def flagInit : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Flag"⟩], .noneType,
    [.assign (.field (.var "self") "set") (.bool true)], none⟩

private def flagDecl : StructDecl :=
  ⟨"Flag", [("set", .bool)], .none, false, some flagInit, none, [], [], false, []⟩

private def sample : Program :=
  ⟨[flagDecl], [⟨"main", [], .noneType, [], none⟩], []⟩

#guard (checkProgram sample).toOption.isSome

/-- Prove the body obligation for a field assignment and exercise the
construction theorem at every fuel, including both reads of the result. -/
example {m : Machine} {env : Env} {vars : List VarState} {n : Nat}
    (ok : checkProgram sample = .ok ()) (calls : SafeCalls sample n)
    (frame : ScalarFrame sample m.store vars env) :
    Executes (evalCall sample (n + 1) env (.call "Flag" []) [] [] [] false) m
      (fun r store => (∃ v, r = .value v ∧ WholeValue sample (.struct "Flag") v) ∧
        Overwrites env m.store store) := by
  have field : ReceiverField sample flagDecl.name (.field (.var "self") "set") .bool :=
    ⟨by simp [fieldSteps]; rfl, by simp, by simp [pathTy]; rfl⟩
  exact evalInitializerWrites (sd := flagDecl) (fd := flagInit) (params := []) ok rfl rfl rfl rfl
    (by simp) (.cons field (.atom (.bool true)) .nil)
    ⟨rfl, by simp, by simp, by simp, .nil, by simp [MutChangeable, mutNames]⟩ calls frame

end MojoGrimoireTest.Soundness.InitializerCall
