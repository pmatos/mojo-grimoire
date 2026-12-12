import MojoGrimoire.Soundness.InitializerBody

/-! An initializer calls the same function twice with a mutable parameter.
An intervening assignment to that parameter reads its new value. -/

namespace MojoGrimoireTest.Soundness.InitializerEffects

open MojoGrimoire.Elab MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Param := ⟨.mutable, "x", .int⟩
private def bump : FunDecl :=
  ⟨"bump", [x], .int, [.assign (.var "x") (.binary .add (.place (.var "x")) (.int 1)),
    .ret (some (.place (.var "x")))], none⟩

private def first : Place := .field (.var "self") "first"
private def last : Place := .field (.var "self") "last"
private def next : Expr := .call "bump" [.place (.var "x")]
private def makePair : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Pair"⟩, x], .noneType,
    [.assign first next, .assign (.var "x") (.binary .add (.place (.var "x")) (.int 2)),
     .assign last next], none⟩

private def pair : StructDecl :=
  ⟨"Pair", [("first", .int), ("last", .int)], .none, false, some makePair, none, [], [], false, []⟩

private def sample : Program :=
  ⟨[pair], [bump, ⟨"main", [], .noneType, [], none⟩], []⟩

#guard (checkProgram sample).toOption.isSome
#guard structFree sample "bump"
#guard findCallee sample "bump" == some bump
#guard (SourceProgram.ofCore? sample).isSome
#guard !declaresDestructor pair && elabStruct sample pair == pair
#guard sample.funs.all (opFun sample)

example {n : Nat} (src : sample.IsSource) (ok : checkProgram sample = .ok ())
    (fragment : OpFunctions sample) (free : structFree sample "bump" = true) :
    SafeInitializerBody sample pair makePair n := by
  have callee : ScalarCallee sample "bump" bump := fragment.callee free rfl
  have a : ReceiverField sample pair.name first .int :=
    ⟨by simp [fieldSteps, first]; rfl, by simp [first], by simp [typeOfPath, first]; rfl⟩
  have b : ReceiverField sample pair.name last .int :=
    ⟨by simp [fieldSteps, last]; rfl, by simp [last], by simp [typeOfPath, last]; rfl⟩
  have ordinary : ∀ p ∈ [x], scalarParam p = true ∧ isTempName p.name = false := by
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, by rw [isTempName, String.startsWith_string_eq_false_iff]; decide⟩
  have read : ReceiverFree sample (.place (.var "x")) := .var (by decide)
  have change : ReceiverFree sample next :=
    .call (by decide) callee (fun p mem => (ordinary p mem).1) (by simpa using read)
  have source {fresh : Bool} : InitializerSource sample pair.name [x] fresh next .int :=
    .effect fragment ordinary change (.inl rfl)
  refine safeSourceInitializerWrites (params := [x]) ⟨sample, src⟩ ok rfl rfl rfl rfl
    (fun p mem => .inl (ordinary p mem).1) (noDeinit_of fragment.1) ?_ n
  exact .cons a source (.param (p := x) (by simp) rfl rfl
    (.effect fragment ordinary (.binary read (.int 2)) (.inl rfl)) (.cons b source .nil))

end MojoGrimoireTest.Soundness.InitializerEffects
