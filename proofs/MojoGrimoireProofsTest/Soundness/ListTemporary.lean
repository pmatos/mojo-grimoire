import MojoGrimoireTest.Soundness.ListCallOutcome
import MojoGrimoireProofs.Soundness.ListTemporary

/-! A borrowed literal is built from its operands when the arguments are read. -/

namespace MojoGrimoireTest.Soundness.ListTemporary
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

example {p : Program} {s out : MojoGrimoire.Check.State} {u : Ty} {l : List Place × Nat}
    (ok : (checkArg p .call "show" ⟨.read, "xs", .list u⟩ .call (.list (.list .int) [])).run s =
      .ok (l, out)) : u = .int ∧ l.1 = [] := by
  have checked := checkListTemporary (prog := p) (s := s) (P := []) (u := .int) (es := [])
    (.inl rfl) (by simp) (by simp) "show" "xs" u s.changes l out ok
  exact ⟨checked.2.1.symm, checked.2.2.2⟩

/-- Compose preparation and ordinary-rank loading through the actual
argument lists, for any number of checked scalar elements. -/
example {p : Program} {s : MojoGrimoire.Check.State} {u : Ty} {env : Env} {m : Machine}
    {es : List Expr} {fuel : Nat} (elem : u = .int ∨ u = .bool)
    {P : List (Name × Ty)} {out : MojoGrimoire.Check.State} {l : List Place × Nat}
    (exprs : ∀ e ∈ es, opExpr p P e = true)
    (each : ∀ e ∈ es, CheckReads (checkArg p .call (typeName (.list u)) ⟨.owned, "value", u⟩ .operand e)
      s (fun l => ScalarTypedAs p (Strict s) s.vars e u ∧ l.1 = ScalarCheck.scalarPlaces e))
    (ok : (checkArg p .call "show" ⟨.read, "xs", .list u⟩ .call (.list (.list u) es)).run s = .ok (l, out))
    (live : Strict s) (frame : ScalarFrame p m.store s.vars env)
    (calls : SafeCalls p (fuel + 1)) :
    RunsAs (do
      let ps ← evalArgs p (fuel + 2) env [⟨.read, "xs", .list u⟩] [.list (.list u) es]
      loadArgs p (fuel + 1) env ps) m (fun args after =>
        ∃ loc v, args = [.temp ⟨loc, []⟩] ∧ after.store[loc]? = some v ∧ LocalValue (.list u) v) := by
  have checked := checkListTemporary elem exprs each "show" "xs" u s.changes l out ok
  have typed : ∀ e ∈ es, ScalarTyped p s.vars e u := fun e mem => (checked.2.2.1 e mem).strict live
  refine RunsAs.bind (argsOrder (prepareArg_listTemporary frame elem typed calls "xs" _ _ _)
    (post := fun ps s => ∃ os, ps = [.temp (.literal os [])] ∧
      ∀ o ∈ os, OperandAt s.store u o) ?_) ?_
  · rintro _ _ ⟨-, os, rfl, -, all⟩
    exact argsDone ⟨os, rfl, all⟩
  · rintro _ s ⟨os, rfl, all⟩
    rw [loadArgs]
    apply RunsAs.nested 1
    simp [loadFirst, listTemporary_rank all, List.mapM_cons]
    refine (loadArg_listTemporary (prog := p) (m := s) elem all (Overwrites.refl env _) fuel).bind ?_
    rintro _ _ ⟨rfl, rfl, value⟩
    apply RunsAs.pure
    refine ⟨s.store.size, rfl, _, ?_, value⟩
    simp

private def params : List Param := [⟨.read, "a", .list .int⟩, ⟨.read, "b", .list .bool⟩]
private def args : List Expr := [.list (.list .int) [.place (.var "x"), .int 3], .list (.list .bool) []]
private def locals : Env := [("x", ⟨⟨0, []⟩, true, .int, false⟩)]
private def before : Machine := ⟨#[.int 5], #[], 100⟩
private def pending := evalArgs ⟨[], [], []⟩ 100 locals params args
private def load (fuel : Nat) := do
  let ps ← pending
  loadArgs ⟨[], [], []⟩ fuel locals ps

private def observed {α : Type} (act : EvalM α) :=
  let (result, m) := act.run before
  (result, m.store.toList)

#guard observed pending matches
  (.ok [.temp (.literal [.loc ⟨0, []⟩, .val (.intLit 3)] []), .temp (.literal [] [])], [.int 5])
#guard observed (load 2) matches (.error (.error .outOfFuel), [.int 5])
#guard observed (load 100) matches
  (.ok [.temp ⟨1, []⟩, .temp ⟨2, []⟩], [.int 5, .list [.int 5, .int 3], .list []])

private def decls (mode : String) : String :=
  "def show(" ++ mode ++ "xs: List[Int]):\n    print(len(xs))\n\n" ++
  "def flags(xs: List[Bool]):\n    print(len(xs))\n\ndef main():\n    "

private def forms : String := decls "" ++ "show([1, 2])\n    show(List[Int]())\n    show([])\n" ++
  "    flags([True, False])\n    flags(List[Bool]())\n    flags([])\n"

private def body : Option (List Stmt) := do
  let p ← (MojoGrimoire.Parse.parse forms).toOption
  return (← findFun p "main").body

#guard body matches some [
  .expr (.call "show" [.list (.list .int) [.int 1, .int 2]]),
  .expr (.call "show" [.list (.list .int) []]),
  .expr (.call "show" [.list (.list .int) []]),
  .expr (.call "flags" [.list (.list .bool) [.bool true, .bool false]]),
  .expr (.call "flags" [.list (.list .bool) []]),
  .expr (.call "flags" [.list (.list .bool) []])]

#guard listCallOutcome 1000 forms == some (.finished ["2", "0", "0", "2", "0", "0"])

private def late : String :=
  "def bump(mut x: Int) -> Int:\n    x += 1\n    print(x)\n    return x\n\n" ++
  "def inspect(xs: List[Int], y: Int, zs: List[Int]):\n" ++
  "    print(xs[0], xs[1], y, zs[0], zs[1])\n\ndef main():\n    var x = 1\n" ++
  "    inspect([x, bump(x)], bump(x), [x, bump(x)])\n    print(x)\n"

#guard listCallOutcome 1000 late == some (.finished ["2", "3", "4", "4 2 3 4 4", "4"])

private def reject (text : String) : Option CheckError := do
  let .rejected r ← listCallOutcome 1000 text | none
  return r.error

#guard reject (decls "" ++ "show([True])\n") matches some (.typeMismatch ..)
#guard reject (decls "" ++ "show(List[Bool]())\n") matches some (.typeMismatch ..)
#guard reject (decls "mut " ++ "show([1, 2])\n") matches some (.immutablePlace ..)

end MojoGrimoireTest.Soundness.ListTemporary
