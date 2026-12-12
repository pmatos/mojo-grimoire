import MojoGrimoire.Soundness.ScalarFunctions

/-! A nested receiver populated through a fieldwise construction, a
mutable scalar parameter, and reads of previously written fields. -/

namespace MojoGrimoireTest.Soundness.InitializerBody

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Param := ⟨.mutable, "x", .int⟩
private def payload : Place := .field (.var "self") "payload"
private def count : Place := .field (.var "self") "n"

private def makeBox : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct "Box"⟩, x], .noneType,
    [.assign payload (.call "Inner" [.place (.var "x"), .int 0]),
     .assign (.field payload "b") (.place (.field payload "a")),
     .assign count (.int 5),
     .assign (.field payload "a") (.place count)], none, false⟩

private def inner : StructDecl :=
  ⟨"Inner", [("a", .int), ("b", .int)], .none, true, none, none, [], [], false, []⟩

private def box : StructDecl :=
  ⟨"Box", [("payload", .struct "Inner"), ("n", .int)], .none, false, some makeBox, none, [], [], false, []⟩

private def sample : Program :=
  ⟨[inner, box], [⟨"main", [], .noneType, [], none, false⟩], []⟩

#guard (checkProgram sample).toOption.isSome

private theorem writes : InitializerWrites sample box.name [x] (!box.fields.isEmpty) makeBox.body := by
  have a : ReceiverField sample box.name (.field payload "a") .int :=
    ⟨by simp [fieldSteps, payload]; rfl, by simp, by simp [typeOfPath, payload]; rfl⟩
  have b : ReceiverField sample box.name (.field payload "b") .int :=
    ⟨by simp [fieldSteps, payload]; rfl, by simp, by simp [typeOfPath, payload]; rfl⟩
  have n : ReceiverField sample box.name count .int :=
    ⟨by simp [fieldSteps, count]; rfl, by simp [count], by simp [typeOfPath, count]; rfl⟩
  have innerField : ReceiverField sample box.name payload (.struct "Inner") :=
    ⟨by simp [fieldSteps, payload]; rfl, by simp [payload], by simp [typeOfPath, payload]; rfl⟩
  refine .cons innerField (.construct (sd := inner) rfl rfl rfl rfl ?_)
    (.cons b (.read a (.inl rfl)) (.cons n (.atom (.int 5)) (.cons a (.read n (.inl rfl)) .nil)))
  intro arg t mem
  simp [inner] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .param (p := x) (by simp) rfl
  · exact .int _

/-- A real mutable actual argument and both receiver reads. -/
example {m : Machine} {env : Env} {n : Nat}
    (ok : checkProgram sample = .ok ()) (calls : SafeCalls sample n)
    (frame : ScalarFrame sample m.store [paramState x] env) :
    Executes (evalCall sample (n + 1) env (.call "Box" [.place (.var "x")]) [] [] [] false) m
      (fun r store => (∃ w, r = .value w ∧ WholeValue sample (.struct "Box") w) ∧
        Overwrites env m.store store) := by
  have typed : ScalarTyped sample [paramState x] (.place (.var "x")) .int :=
    .var (v := paramState x) rfl (.inr (.inr rfl)) (.inl rfl) (fun _ => rfl)
  apply evalInitializerWrites (sd := box) (fd := makeBox) (params := [x])
    (args := [.place (.var "x")]) ok rfl rfl rfl rfl _ writes _ calls frame
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact .inl rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro a p mem _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact typed
    · rintro a p mem _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact evalTyped typed
    · rintro a p mem _
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact ⟨_, rfl⟩
    · exact .cons (by simp [mutNames]) .nil
    · intro y mem v found
      obtain rfl := List.mem_singleton.mp mem
      obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
      rfl

end MojoGrimoireTest.Soundness.InitializerBody
