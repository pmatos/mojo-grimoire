import MojoGrimoire.Soundness.InitializerBody

/-! An initializer calls the same function twice with a mutable parameter.
The same field occurs on either side of the nested second call. -/

namespace MojoGrimoireTest.Soundness.InitializerEffects

open MojoGrimoire.Elab MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Param := ⟨.mutable, "x", .int⟩
private def bump : FunDecl :=
  ⟨"bump", [x], .int, [.assign (.var "x") (.binary .add (.place (.var "x")) (.int 1)),
    .ret (some (.place (.var "x")))], none⟩

private def mix : FunDecl :=
  ⟨"mix", [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩, ⟨.read, "c", .int⟩], .int,
   [.ret (some (.binary .add (.binary .add (.place (.var "a")) (.place (.var "b")))
     (.place (.var "c"))))], none⟩

private def first : Place := .field (.var "self") "first"
private def last : Place := .field (.var "self") "last"
private def next : Expr := .call "bump" [.place (.var "x")]
private def combine : Expr :=
  .call "mix" [.place first, next, .binary .add (.place first) (.int 1)]
private def makePair : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Pair"⟩, x], .noneType,
    [.assign first next, .assign (.var "x") (.binary .add (.place (.var "x")) (.int 2)),
     .assign last combine], none⟩

private def pair : StructDecl :=
  ⟨"Pair", [("first", .int), ("last", .int)], .none, false, some makePair, none, [], [], false, []⟩

private def sample : Program :=
  ⟨[pair], [bump, mix, ⟨"main", [], .noneType, [], none⟩], []⟩

#guard (checkProgram sample).toOption.isSome
#guard structFree sample "bump"
#guard structFree sample "mix"
#guard findCallee sample "bump" == some bump
#guard (SourceProgram.ofCore? sample).isSome
#guard !declaresDestructor pair && elabStruct sample pair == pair
#guard sample.funs.all (opFun sample)

-- A mutable receiver field needs a different guarantee about writes.
example : ¬ InitializerExpr sample pair.name (.call "bump" [.place first]) := by
  intro expr
  cases expr with
  | call _ _ found fields _ =>
    have target : findCallee sample "bump" = some bump := rfl
    cases Option.some.inj (found.symm.trans target)
    exact fields (.place first) x (by simp [bump]) rfl (.var "self") "first" rfl

example {n : Nat} (src : sample.IsSource) (ok : checkProgram sample = .ok ())
    (fragment : OpFunctions sample) (free : structFree sample "bump" = true)
    (mixFree : structFree sample "mix" = true) :
    SafeInitializerBody sample pair makePair n := by
  have a : ReceiverField sample pair.name first .int :=
    ⟨by simp [fieldSteps, first]; rfl, by simp [first], by simp [typeOfPath, first]; rfl⟩
  have b : ReceiverField sample pair.name last .int :=
    ⟨by simp [fieldSteps, last]; rfl, by simp [last], by simp [typeOfPath, last]; rfl⟩
  have ordinary : ∀ p ∈ [x], scalarParam p = true ∧ isTempName p.name = false := by
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, by rw [isTempName, String.startsWith_string_eq_false_iff]; decide⟩
  have read : InitializerExpr sample pair.name (.place (.var "x")) := .var (by decide)
  have change : InitializerExpr sample pair.name next :=
    .call (fd := bump) (by decide) free rfl (by simp [bump]) (by simpa using read)
  have field : InitializerExpr sample pair.name (.place first) :=
    .field (by simp [first, fieldRead, placeRoot, List.lookup, pathTy]; rfl)
  have combined : InitializerExpr sample pair.name combine := by
    refine .call (fd := mix) (by decide) mixFree rfl ?_ ?_
    · intro a p mem changeable
      have hp := (List.of_mem_zip mem).2
      simp only [mix, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> cases changeable
    · intro a mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact field
      · exact change
      · exact .binary field (.int 1)
  have source {fresh : Bool} : InitializerSource sample pair.name [x] fresh next .int :=
    .effect fragment ordinary change (.inl rfl)
  refine safeSourceInitializerWrites (params := [x]) ⟨sample, src⟩ ok rfl rfl rfl rfl
    (fun p mem => .inl (ordinary p mem).1) (noDeinit_of fragment.1) ?_ n
  exact .cons a source (.param (p := x) (by simp) rfl rfl
    (.effect fragment ordinary (.binary read (.int 2)) (.inl rfl))
    (.cons b (.effect fragment ordinary combined (.inl rfl)) .nil))

end MojoGrimoireTest.Soundness.InitializerEffects
