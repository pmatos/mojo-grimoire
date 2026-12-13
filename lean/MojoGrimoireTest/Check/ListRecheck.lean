import MojoGrimoire.Check.ListRecheck
import MojoGrimoire.Check.InitializerParam
import MojoGrimoireTest.Soundness.ListCallOutcome

/-! A list element must stay valid until all arguments have been evaluated. -/

namespace MojoGrimoireTest.Check.ListRecheck
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoireTest.Soundness

private def xsParam : Param := ⟨.mutable, "xs", .list .int⟩
private def xs := paramState xsParam

private theorem direct : ∀ os m sub tmp, xs.access ≠ .alias os m sub tmp := by
  rw [xs, paramState_mutable (p := xsParam) rfl]
  simp

private def firstElement : Place := .index (.var "xs") (.int 0)
private def param (c : Conv) (n : Name) : Param := ⟨c, n, .int⟩
private def shrink (x : Name) : Expr := .call "shrink" [.place (.var x)]

/-- The selected element is second. Even when a nested call has already
changed xs, a later change of xs is ruled out after the element's mark. -/
example {p : Program} {s out : State} {t : Ty} {c : Conv}
    (mode : c = .read ∨ c = .mutable)
    (sig : callSig p "f" = .ok ⟨none, [param .read "a", param c "b", param .read "c"], .noneType, none, false⟩)
    (ok : (checkExprAs p false (.call "f" [shrink "xs", .place firstElement, shrink "ys"])).run s = .ok (t, out)) :
    ∃ fit start, ∃ mid checked : State, ∃ left right,
      (checkArgs p fit "f" .call [param .read "a"] [shrink "xs"] 3 3).run s = .ok (left, start) ∧
      (checkArg p fit "f" (param c "b") .call (.place firstElement)).run start =
        .ok (([firstElement], mid.changes.length), mid) ∧
      (checkArgs p fit "f" .call [param .read "c"] [shrink "ys"] 3 3).run mid = .ok (right, checked) ∧
      (checked.live = true → checked.phase = .flow →
        checked.vars.find? (·.name == "xs") = some xs →
        ("xs", []) ∉ checked.changes.drop mid.changes.length) := by
  obtain ⟨marks, checked, run, rechecked⟩ := checkExprAs_listRecheck sig ok
  obtain ⟨start, mid, left, right, pre, arg, post, safe⟩ :=
    checkArgs_listElement (before := [shrink "xs"]) (left := [param .read "a"])
      (x := "xs") (i := .int 0) (prm := param c "b") (right := [param .read "c"]) (after := [shrink "ys"])
      rfl mode run rechecked
  exact ⟨_, _, _, _, _, _, pre, arg, post, fun live flow found =>
    safe live flow found (u := .int) (paramState_ty xsParam) direct⟩

private def state : State :=
  { vars := [xs, paramState ⟨.mutable, "ys", .list .int⟩], live := true, stale := [],
    changes := [("xs", []), ("ys", [])], resolved := [] }

-- The successful recheck really includes a change after the mark.
example : ("xs", []) ∉ state.changes.drop 1 := by
  exact recheckLocs_listElement (prog := ⟨[], [], []⟩) (ks := [([firstElement], 1)])
    (s := state) (out := state) (x := "xs") (k := 1) (i := .int 0) (v := xs) (u := .int)
    rfl (.head _) rfl rfl rfl (paramState_ty xsParam) direct

-- Both parameter modes give the same marks and leave both list bindings intact.
private def middle (mode : Conv) : Bool :=
  let p : Program := ⟨[], [⟨"shrink", [xsParam], .int, [.ret (some (.int 0))], none⟩], []⟩
  let entry := {state with changes := []}
  let args := [shrink "xs", .place firstElement, shrink "ys"]
  let ps := [param .read "a", param mode "b", param .read "c"]
  match (checkArgs p .call "f" .call ps args 3 3).run entry with
  | .error _ => false
  | .ok (ks, checked) => ks == [([], 1), ([firstElement], 1), ([], 2)] &&
      checked == state

#guard middle .read
#guard middle .mutable

private def recheck (k : Nat) := recheckArgs ⟨[], [], []⟩ [.place firstElement] [([firstElement], k)]

#guard (recheck 0).run state matches .error (.invalidatedReference _)
#guard (recheck 1).run state matches .ok _
#guard (recheck 0).run {state with phase := .type} matches .ok _
#guard (recheck 0).run {state with live := false} matches .ok _

private def popLast := "def shrink(mut xs: List[Int]) -> Int:\n    var k = xs.pop()\n    return k\n\n"

private def sample (params body args : String) (nested : String := popLast) : String :=
  nested ++
  s!"def combine({params}):\n    {body}\n\n" ++
  "def main():\n    var xs: List[Int] = [3, 5]\n    var ys: List[Int] = [2, 4]\n" ++
  s!"    combine({args})\n    print(xs[0], len(xs), len(ys))\n"

private def mutableCall (last : String) :=
  listCallOutcome 10000 (sample "a: Int, mut b: Int, c: Int" "b += a + c" s!"shrink(xs), xs[0], {last}")

#guard mutableCall "shrink(ys)" == some (.finished ["12 1 1"])
#guard mutableCall "shrink(ys) + 1" == some (.finished ["13 1 1"])
#guard mutableCall "shrink(xs)" matches some (.rejected {error := .invalidatedReference _, ..})
#guard mutableCall "shrink(ys) + shrink(xs)" matches some (.rejected {error := .invalidatedReference _, ..})
#guard listCallOutcome 10000 (sample "a: Int, b: Int" "print(a, b)" "xs[1], shrink(xs)") matches
  some (.rejected {error := .invalidatedReference _, ..})
#guard listCallOutcome 10000 (sample "a: List[Int], b: Int, c: List[Int]" "print(len(a), b, len(c))"
  "xs, shrink(xs), xs") == some (.finished ["1 5 1", "3 1 2"])

-- A change to an element keeps its location. The late read sees the new value.
#guard listCallOutcome 10000 (sample "a: Int, b: Int" "print(a, b)" "xs[1], bump(xs[1])"
  "def bump(mut a: Int) -> Int:\n    a += 1\n    return a\n\n") == some (.finished ["6 6", "3 2 2"])

end MojoGrimoireTest.Check.ListRecheck
