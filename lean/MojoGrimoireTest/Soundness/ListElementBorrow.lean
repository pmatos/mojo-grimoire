import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Soundness.ListElementBorrow

/-! A mutable list element is passed in place, even for an integer. -/

namespace MojoGrimoireTest.Soundness.ListElementBorrow
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

private def first : Expr := .place (.index (.var "xs") (.int 0))
private def param : Param := ⟨.mutable, "a", .int⟩

private theorem checkedFirst {p : Program} {s mid : MojoGrimoire.Check.State} {l : List Place × Nat}
    (mode : ScalarMode s) (locals : LocalVars ["xs"] [] [] s.vars)
    (ok : (checkArg p .call "f" param .call first).run s = .ok (l, mid)) :
    CheckedListElement p s "xs" (.int 0) .int := by
  have index (ref : Bool) : CheckReads (checkExprAs p ref (.int 0)) s
      (ScalarTypedAs p (Strict s) s.vars (.int 0)) := by
    rw [checkExprAs_int]
    exact CheckReads.pure _ (.int 0)
  exact (checkListElementArgument (x := "xs") mode locals (by simp) rfl (by intros; simp)
    (by intros; simp) index .call "f" "a" .call .int s.changes l mid ok).2.1

/-- Even with an intervening argument, the list cannot be borrowed
before its mutable element. -/
example {p : Program} {s mid out : MojoGrimoire.Check.State} {l : List Place × Nat} {t : Ty}
    (mode : ScalarMode s) (locals : LocalVars ["xs"] [] [] s.vars)
    (callee : callSig p "f" = .ok ⟨none, [⟨.read, "c", .list .int⟩,
      ⟨.read, "b", .int⟩, param], .noneType, none, false⟩)
    (passed : (checkArg p .call "f" param .call first).run s = .ok (l, mid)) :
    (checkExprAs p false (.call "f" [.place (.var "xs"), .int 1, first])).run s ≠ .ok (t, out) := by
  intro ok
  have checked := checkedFirst mode locals passed
  have apart := checked.apart (name := "a") (after := [])
    (before := [(.place (.var "xs"), ⟨.read, "c", .list .int⟩), (.int 1, ⟨.read, "b", .int⟩)])
    callee ok rfl
  cases checked with
  | element found access ty _ _ _ _ =>
    exact apart (.place (.var "xs"), ⟨.read, "c", .list .int⟩) (by simp)
      (.root found ty access.notAlias (.inl rfl))

/-- The selected argument reaches an integer through one list step. -/
example {p : Program} {s mid : MojoGrimoire.Check.State} {l : List Place × Nat} {env : Env} {m : Machine}
    {fuel : Nat} (mode : ScalarMode s) (locals : LocalVars ["xs"] [] [] s.vars)
    (passed : (checkArg p .call "f" param .call first).run s = .ok (l, mid))
    (live : Strict s) (frame : ScalarFrame p m.store s.vars env) (calls : SafeCalls p (fuel + 1)) :
    RunsAs (evalArgs p (fuel + 2) env [param] [first]) m (fun args after => ∃ loc j w,
      args = [.arg (.place ⟨loc, [.elem j]⟩)] ∧ partAt after.store ⟨loc, [.elem j]⟩ = some w ∧
      ScalarValue .int w) := by
  refine argsOrder (prepareArg_listElement (checkedFirst mode locals passed) live frame calls "a" _ _ _) ?_
  rintro _ _ ⟨-, _, loc, j, w, -, -, -, rfl, slot, typed⟩
  exact argsDone ⟨loc, j, w, rfl, slot, typed⟩

private def blank : MojoGrimoire.Check.State :=
  { vars := [SlotPreservation.vacant "xs" (.list .int) []], live := true,
    stale := [], changes := [], resolved := [] }

private def passing := checkArg ⟨[], [], []⟩ .call "f" param .call first

#guard (passing.run blank) matches .error (.uninitializedUse ..)
#guard (passing.run {blank with live := false}) matches .ok _
#guard (passing.run {blank with phase := .type}) matches .ok _

private def prepared (fuel : Nat) :=
  let env : Env := [("xs", ⟨⟨0, []⟩, true, .list .int, false⟩)]
  let m : Machine := ⟨#[.list [.int 3]], #[], 100⟩
  ((evalArgs ⟨[], [], []⟩ fuel env [param] [first]).run m).1

#guard prepared 1 matches .error (.error .outOfFuel)
#guard prepared 100 matches .ok [.arg (.place ⟨0, [.elem 0]⟩)]

private def sample (xs : String) : String :=
  "def next(mut i: Int) -> Int:\n    i += 1\n    print(i)\n    return i\n\n" ++
  "def bump(mut a: Int, b: Int):\n    a += b\n\n" ++
  "def flip(mut b: Bool):\n    b = not b\n\n" ++
  "def main():\n    var xs: List[Int] = " ++ xs ++ "\n    var i = 0\n" ++
  "    bump(xs[next(i)], next(i))\n    var ys: List[Bool] = [True]\n    flip(ys[0])\n" ++
  "    print(i, xs[0], xs[1], xs[2], ys[0])\n"

private def outcome (text : String) : Option Outcome := do
  let p ← (MojoGrimoire.Parse.parse text).toOption
  let source ← SourceProgram.ofCore? p
  match checkSource source with
  | .error r => return .rejected r
  | .ok ir =>
    let _ ← (checkElaborated ir).toOption
    return runMain ir.core 1000

-- The second argument changes i again, after the element was chosen.
#guard outcome (sample "[10, 20, 30]") == some (.finished ["1", "2", "2 10 22 30 False"])
#guard outcome (sample "[10]") == some (.failed .indexOutOfBounds ["1"])

private def reject (body : String) : Option CheckError := do
  let .rejected r ← outcome ("def bump(mut a: Int):\n    a += 1\n\n" ++ body) | none
  return r.error

#guard reject "def main():\n    var xs: List[Int]\n    bump(xs[0])\n" matches some (.uninitializedUse ..)
#guard reject "def main():\n    var xs: List[Bool] = [False]\n    bump(xs[0])\n" matches some (.typeMismatch ..)
#guard reject ("def forward(xs: List[Int]):\n    bump(xs[0])\n\n" ++
  "def main():\n    var xs: List[Int] = [1]\n    forward(xs)\n") matches some (.immutablePlace ..)

end MojoGrimoireTest.Soundness.ListElementBorrow
