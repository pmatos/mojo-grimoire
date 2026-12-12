import MojoGrimoire.Soundness.ScalarFunctions

/-!
The recursive Box initializer in the source test in InitializerCall.
Exercise both replacement orders and the same independent argument with
an empty and a whole receiver. Ordinary functions are unused here.
-/

namespace MojoGrimoireTest.Soundness.InitializerRecursion
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

private def n : Param := ⟨.read, "n", .int⟩
private def arg : Expr := .place (.var "n")
private def next : Expr := .binary .add arg (.int 1)
private def first : Place := .field (.var "self") "n"
private def last : Place := .field (.var "self") "m"

private def branch (k : Int) (e : Expr) : Stmt :=
  .ifElse (.binary .eq arg (.int k)) [.ret (some (.call "Box" [e]))] []

private def ctor : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Box"⟩, n], .noneType, [
    branch 1 next,
    .assign first arg,
    .assign last (.binary .add (.place first) (.int 1)),
    branch 4 (.place last),
    branch 6 next], none, false⟩

private def box : StructDecl :=
  ⟨"Box", [("n", .int), ("m", .int)], .none, false, some ctor, none, [], [], false, []⟩

private def prog : Program := ⟨[box], [⟨"main", [], .noneType, [], none, false⟩], []⟩

#guard (checkProgram prog).toOption.isSome && (SourceProgram.ofCore? prog).isSome &&
  !declaresDestructor box && elabStruct prog box == box && prog.funs.all (opFun prog)
#guard !aliasesSelf [] (.call "Box" [next]) && aliasesSelf [] (.call "Box" [.place last])

private theorem ordinary {prog : Program} :
    ∀ p ∈ [n], (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false := by
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.inl rfl, by rw [isTempName, String.startsWith_string_eq_false_iff]; decide⟩

example (ok : checkProgram prog = .ok ()) (src : prog.IsSource) (fragment : OpFunctions prog) (fuel : Nat) :
    SafeInitializerBody prog box ctor fuel := by
  have read : InitializerExpr prog "Box" [n] arg := .var rfl
  have plus : InitializerExpr prog "Box" [n] next := .binary read (.int 1)
  have recur {fresh : Bool} {tail : List Stmt} {e : Expr} (k : Int)
      (value : InitializerExpr prog "Box" [n] e) (rest : InitializerWrites prog "Box" [n] false tail) :
      InitializerWrites prog "Box" [n] fresh (branch k e :: tail) :=
    .branch (.effect fragment ordinary (.binary read (.int k)) (.inr rfl))
      (.recur fragment ordinary (by simp; exact fun _ => value)
        (by simp [initializerForward, initializerBorrow_false (opArg_of_expr value.operand)]) (by simp [n]) .nil) .nil rest
  have firstPath : ReceiverField prog "Box" first .int :=
    ⟨by simp [fieldSteps, first]; rfl, by simp [first], by simp [typeOfPath, first]; rfl⟩
  have lastPath : ReceiverField prog "Box" last .int :=
    ⟨by simp [fieldSteps, last]; rfl, by simp [last], by simp [typeOfPath, last]; rfl⟩
  have previous : InitializerExpr prog "Box" [n] (.place first) :=
    .field (by simp [first, fieldRead, initializerPlaces, placeRoot, pathTy]; rfl)
  have filled : InitializerExpr prog "Box" [n] (.place last) :=
    .field (by simp [last, fieldRead, initializerPlaces, placeRoot, pathTy]; rfl)
  exact safeSourceInitializerWrites (params := [n]) ⟨prog, src⟩ ok rfl rfl rfl rfl
    (fun p mem => (ordinary p mem).1) (noDeinit_of fragment.1)
    (recur 1 plus (.cons firstPath (.atom (.param (p := n) (by simp) rfl))
      (.cons lastPath (.effect fragment ordinary (.binary previous (.int 1)) (.inl rfl))
        (recur 4 filled (recur 6 plus .nil))))) fuel

end MojoGrimoireTest.Soundness.InitializerRecursion
