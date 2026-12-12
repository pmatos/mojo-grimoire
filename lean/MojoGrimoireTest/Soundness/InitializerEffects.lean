import MojoGrimoire.Soundness.ScalarFunctions

/-! Two initializers share a prefix and pass an initialized field alongside
a mutable argument. One executes the call in a loop and branches on
the accumulated result. A third joins two writes to a missing field.
The remaining cases exercise early returns inside the arms and loops. -/

namespace MojoGrimoireTest.Soundness.InitializerEffects

open MojoGrimoire.Elab MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Param := ⟨.mutable, "x", .int⟩
private def bump : FunDecl :=
  ⟨"bump", [x], .int, [.assign (.var "x") (.binary .add (.place (.var "x")) (.int 1)),
    .ret (some (.place (.var "x")))], none, false⟩

private def mix : FunDecl :=
  ⟨"mix", [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩, ⟨.read, "c", .int⟩], .int,
   [.ret (some (.binary .add (.binary .add (.place (.var "a")) (.place (.var "b")))
     (.place (.var "c"))))], none, false⟩

private def first : Place := .field (.var "self") "first"
private def last : Place := .field (.var "self") "last"
private def next : Expr := .call "bump" [.place (.var "x")]
private def combine : Expr :=
  .call "mix" [.place first, next, .binary .add (.place first) (.int 1)]
private def accumulate : Expr := .call "mix" [.place first, next, .place last]

private def makePair (loop : Bool) : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Pair"⟩, x], .noneType,
    .assign first next :: .assign (.var "x") (.binary .add (.place (.var "x")) (.int 2)) ::
    (if loop then [
      .assign last (.place first),
      .whileLoop (.binary .lt (.place (.var "x")) (.int 9)) [.assign last accumulate],
      .ifElse (.binary .gt (.place last) (.int 12)) [.assign first (.place last)] []]
    else [.assign last combine]), none, false⟩

private def pair (fd : FunDecl) : StructDecl :=
  ⟨"Pair", [("first", .int), ("last", .int)], .none, false, some fd, none, [], [], false, []⟩

private def sample (fd : FunDecl) : Program :=
  ⟨[pair fd], [bump, mix, ⟨"main", [], .noneType, [], none, false⟩], []⟩

private def accepted (fd : FunDecl) : Bool :=
  let prog := sample fd
  (checkProgram prog).toOption.isSome && (SourceProgram.ofCore? prog).isSome &&
    !declaresDestructor (pair fd) && elabStruct prog (pair fd) == pair fd &&
    prog.funs.all (opFun prog) && structFree prog "bump" && structFree prog "mix" &&
    findCallee prog "bump" == some bump && findCallee prog "mix" == some mix

#guard accepted (makePair false)
#guard accepted (makePair true)

-- A mutable receiver field needs a different guarantee about writes.
example (fd : FunDecl) : ¬ InitializerExpr (sample fd) "Pair" [x] (.call "bump" [.place first]) := by
  intro expr
  cases expr with
  | call _ _ found fields _ _ =>
    have target : findCallee (sample fd) "bump" = some bump := rfl
    cases Option.some.inj (found.symm.trans target)
    exact fields (.place first) x (by simp [bump]) rfl (.var "self") "first" rfl

private theorem firstPath (fd : FunDecl) : ReceiverField (sample fd) "Pair" first .int :=
  ⟨by simp [fieldSteps, first]; rfl, by simp [first], by simp [typeOfPath, first]; rfl⟩

private theorem lastPath (fd : FunDecl) : ReceiverField (sample fd) "Pair" last .int :=
  ⟨by simp [fieldSteps, last]; rfl, by simp [last], by simp [typeOfPath, last]; rfl⟩

private theorem ordinary {prog : Program} :
    ∀ p ∈ [x], (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false := by
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.inl rfl, by rw [isTempName, String.startsWith_string_eq_false_iff]; decide⟩

private theorem bumpExpr {fd : FunDecl} (free : structFree (sample fd) "bump" = true) :
    InitializerExpr (sample fd) "Pair" [x] next :=
  .call (fd := bump) rfl free rfl (by simp [bump]) (by simp; exact fun _ => .var rfl) rfl

example {n : Nat} (loop : Bool) (src : (sample (makePair loop)).IsSource)
    (ok : checkProgram (sample (makePair loop)) = .ok ())
    (fragment : OpFunctions (sample (makePair loop))) (free : structFree (sample (makePair loop)) "bump" = true)
    (mixFree : structFree (sample (makePair loop)) "mix" = true) :
    SafeInitializerBody (sample (makePair loop)) (pair (makePair loop)) (makePair loop) n := by
  let prog := sample (makePair loop)
  have read : InitializerExpr prog "Pair" [x] (.place (.var "x")) := .var rfl
  have change : InitializerExpr prog "Pair" [x] next := bumpExpr free
  have field : InitializerExpr prog "Pair" [x] (.place first) :=
    .field (by simp [first, fieldRead, initializerPlaces, placeRoot, pathTy]; rfl)
  have combined {e : Expr} (extra : InitializerExpr prog "Pair" [x] e) :
      InitializerExpr prog "Pair" [x] (.call "mix" [.place first, next, e]) := by
    refine .call (fd := mix) rfl mixFree rfl ?_ ?_ ?_
    · intro a p mem changeable
      have hp := (List.of_mem_zip mem).2
      simp only [mix, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> cases changeable
    · intro a mem _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact field
      · exact change
      · exact extra
    · simp [initializerForward, initializerBorrow_false (opArg_of_expr extra.operand),
        initializerBorrow_false (opArg_of_expr field.operand), initializerBorrow_false (opArg_of_expr change.operand)]
  refine safeSourceInitializerWrites (params := [x]) ⟨prog, src⟩ ok rfl rfl rfl rfl
    (fun p mem => (ordinary p mem).1) (noDeinit_of fragment.1) ?_ n
  refine .cons (firstPath _) (.effect fragment ordinary change (.inl rfl))
    (.param (p := x) (by simp) rfl rfl (.effect fragment ordinary (.binary read (.int 2)) (.inl rfl)) ?_)
  cases loop with
  | false =>
    exact .cons (lastPath _) (.effect fragment ordinary (combined (.binary field (.int 1))) (.inl rfl)) .nil
  | true =>
    have previous : InitializerExpr (sample (makePair true)) "Pair" [x] (.place last) :=
      .field (by simp [last, fieldRead, initializerPlaces, placeRoot, pathTy]; rfl)
    exact .cons (lastPath _) (.read (firstPath _) (.inl rfl))
      (.loop (.effect fragment ordinary (.binary read (.int 9)) (.inr rfl))
        (.cons (lastPath _) (.effect fragment ordinary (combined previous) (.inl rfl)) .nil)
        (.branch (.effect fragment ordinary (.binary previous (.int 12)) (.inr rfl))
          (.cons (firstPath _) (.read (lastPath _) (.inl rfl)) .nil) .nil .nil))

-- Both arms fill the missing field. The loop can execute zero times.
private def joining : FunDecl :=
  {makePair false with body := [
    .ifElse (.binary .gt (.place (.var "x")) (.int 3))
      [.assign last (.int 1)]
      [.whileLoop (.binary .lt (.place (.var "x")) (.int 0)) [.assign (.var "x") (.int 0)],
       .assign last (.int 2)],
    .assign first (.place last)]}

#guard accepted joining

example {n : Nat} (src : (sample joining).IsSource) (ok : checkProgram (sample joining) = .ok ())
    (fragment : OpFunctions (sample joining)) :
    SafeInitializerBody (sample joining) (pair joining) joining n := by
  have read : InitializerExpr (sample joining) "Pair" [x] (.place (.var "x")) := .var rfl
  refine safeSourceInitializerWrites (params := [x]) ⟨sample joining, src⟩ ok rfl rfl rfl rfl
    (fun p mem => (ordinary p mem).1) (noDeinit_of fragment.1) ?_ n
  exact .branch (.effect fragment ordinary (.binary read (.int 3)) (.inr rfl))
    (.cons (lastPath _) (.atom (.int 1)) .nil)
    (.loop (.effect fragment ordinary (.binary read (.int 0)) (.inr rfl))
      (.param (p := x) (by simp) rfl rfl (.atom (.int 0)) .nil)
      (.cons (lastPath _) (.atom (.int 2)) .nil))
    (.cons (firstPath _) (.read (lastPath _) (.inl rfl)) .nil)

-- In the first body either arm of a conditional may return. In the
-- second, neither arm reaches the end of the loop body.
private def early (both : Bool) : FunDecl :=
  let read := Expr.place (.var "x")
  let finish := [Stmt.assign last (.place first), .ret none]
  {makePair false with body := .assign first read ::
    if both then [
      .whileLoop (.binary .lt read (.int 4)) [
        .ifElse (.binary .eq read (.int 2)) finish [.assign last next, .ret none]],
      .assign last (.int 9)]
    else [
      .ifElse (.binary .eq next (.int 1)) [.assign last read, .ret none] [],
      .whileLoop (.binary .lt read (.int 4)) [
        .ifElse (.binary .eq read (.int 2)) finish [],
        .assign (.var "x") next],
      .ifElse (.binary .eq read (.int 4)) [.assign last read] [.assign last (.int 8), .ret none],
      .assign first (.place last)]}

#guard accepted (early false)
#guard accepted (early true)

example {n : Nat} (both : Bool) (src : (sample (early both)).IsSource)
    (ok : checkProgram (sample (early both)) = .ok ()) (fragment : OpFunctions (sample (early both)))
    (free : structFree (sample (early both)) "bump" = true) :
    SafeInitializerBody (sample (early both)) (pair (early both)) (early both) n := by
  let prog := sample (early both)
  have read : InitializerExpr prog "Pair" [x] (.place (.var "x")) := .var rfl
  have change : InitializerExpr prog "Pair" [x] next := bumpExpr free
  have finish : InitializerWrites prog "Pair" [x] false [.assign last (.place first), .ret none] :=
    .cons (lastPath _) (.read (firstPath _) (.inl rfl)) (.ret .nil)
  have value : InitializerSource prog "Pair" [x] false (.place (.var "x")) .int :=
    .atom (.param (p := x) (by simp) rfl)
  have test {e : Expr} (simple : InitializerExpr prog "Pair" [x] e) :
      InitializerSource prog "Pair" [x] false e .bool := .effect fragment ordinary simple (.inr rfl)
  refine safeSourceInitializerWrites (params := [x]) ⟨prog, src⟩ ok rfl rfl rfl rfl
    (fun p mem => (ordinary p mem).1) (noDeinit_of fragment.1)
    (.cons (firstPath _) (.atom (.param (p := x) (by simp) rfl)) ?_) n
  cases both with
  | false =>
    exact .branch (test (.binary change (.int 1))) (.cons (lastPath _) value (.ret .nil)) .nil
      (.loop (test (.binary read (.int 4)))
        (.branch (test (.binary read (.int 2))) finish .nil
          (.param (p := x) (by simp) rfl rfl (.effect fragment ordinary change (.inl rfl)) .nil))
        (.branch (test (.binary read (.int 4))) (.cons (lastPath _) value .nil)
          (.cons (lastPath _) (.atom (.int 8)) (.ret .nil))
          (.cons (firstPath _) (.read (lastPath _) (.inl rfl)) .nil)))
  | true =>
    exact .loop (test (.binary read (.int 4)))
      (.branch (test (.binary read (.int 2))) finish
        (.cons (lastPath _) (.effect fragment ordinary change (.inl rfl)) (.ret .nil)) .nil)
      (.cons (lastPath _) (.atom (.int 9)) .nil)

-- The assignment in the first arm follows a return. The last assignment
-- follows two returning arms. Neither can change the caller's argument.
private def unreachable : FunDecl :=
  let read := Expr.place (.var "x")
  {makePair false with body := [
    .assign first next, .assign last read,
    .ifElse (.binary .eq read (.int 4))
      [.ret none, .assign (.var "x") next]
      [.assign last next, .ret none],
    .assign (.var "x") (.binary .add read (.int 1))]}

#guard accepted unreachable

example {n : Nat} (src : (sample unreachable).IsSource) (ok : checkProgram (sample unreachable) = .ok ())
    (fragment : OpFunctions (sample unreachable)) (free : structFree (sample unreachable) "bump" = true) :
    SafeInitializerBody (sample unreachable) (pair unreachable) unreachable n := by
  let prog := sample unreachable
  have read : InitializerExpr prog "Pair" [x] (.place (.var "x")) := .var rfl
  have change : InitializerExpr prog "Pair" [x] next := bumpExpr free
  have write {fresh : Bool} : InitializerSource prog "Pair" [x] fresh next .int :=
    .effect fragment ordinary change (.inl rfl)
  refine safeSourceInitializerWrites (params := [x]) ⟨prog, src⟩ ok rfl rfl rfl rfl
    (fun p mem => (ordinary p mem).1) (noDeinit_of fragment.1) ?_ n
  exact .cons (firstPath _) write (.cons (lastPath _) (.atom (.param (p := x) (by simp) rfl))
    (.branch (.effect fragment ordinary (.binary read (.int 4)) (.inr rfl))
      (.ret (.param (p := x) (by simp) rfl rfl write .nil))
      (.cons (lastPath _) write (.ret .nil))
      (.param (p := x) (by simp) rfl rfl (.effect fragment ordinary (.binary read (.int 1)) (.inl rfl)) .nil)))

end MojoGrimoireTest.Soundness.InitializerEffects
