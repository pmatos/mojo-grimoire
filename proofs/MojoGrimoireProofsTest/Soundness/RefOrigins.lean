import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.RefOrigins

/-!
References and their origins. The examples derive, from
`MojoGrimoire.Soundness.RefOrigins`, what a chain of `ref` bindings gives.
The programs pin what the agreement says and what it does not. A reference
through another points into the same variable, and the value of an index is
taken once, when the reference is bound. A list may shrink under a
reference that the program no longer uses, so the place that the reference
names need not hold a value. The outputs and the rejection are the
reference compiler's (1.3.0.dev2026111905).
-/

namespace MojoGrimoireTest.Soundness.RefOrigins

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

/-- In a function that starts with no reference, `ref r = x` and then
`ref q = r`, accepted and run, leave the run's references at the origins
that the checker records. -/
example {prog : Program} {sig : FunDecl} {s s1 s2 : MojoGrimoire.Check.State} {env env1 env2 : Env}
    {n k : Nat} {m m1 m1' m2 : Machine} (plain : ∀ v ∈ s.vars, ¬ v.access matches .alias ..)
    (one : (checkSimple prog sig (.refDecl "r" (.place (.var "x")))).run s = .ok ((), s1))
    (runOne : (execStmt prog n false env (.refDecl "r" (.place (.var "x")))).run m = (.ok env1, m1))
    (two : (checkSimple prog sig (.refDecl "q" (.place (.var "r")))).run s1 = .ok ((), s2))
    (runTwo : (execStmt prog k false env1 (.refDecl "q" (.place (.var "r")))).run m1' = (.ok env2, m2)) :
    RefFrame s2.vars env2 :=
  refFields_frame (refFields_frame (.start plain env) (.root _) one runOne) (.root _) two runTwo

/-- A reference at `r.f`, where `r` is bound to a reference at `x[i]`, lies
at `x[i].f`. -/
example {env : Env} {i : Expr} {b : Binding} {r : Ref} (bound : env.lookup "r" = some b)
    (origin : At env (.index (.var "x") i) b.ref) (here : At env (.field (.var "r") "f") r) :
    At env (.field (.index (.var "x") i) "f") r :=
  here.rebase bound origin

/-- The outcome of checking and running the source. -/
private def outcome (source : String) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · 1000)

/-- The class that the checker rejects the source with, if it parses and is
rejected. -/
private def rejection (source : String) : Option CheckError :=
  match outcome source with
  | some (.rejected r) => some r.error
  | _ => none

private def chain : String :=
  "def bump(mut n: Int):\n    n += 1\n\n\ndef main():\n    var x: Int = 0\n    ref r = x\n" ++
  "    ref q = r\n    while q < 2:\n        bump(q)\n        print(x, r, q)\n"

#guard outcome chain == some (.finished ["1 1 1", "2 2 2"])

private def indexOnce : String :=
  "def main():\n    var xs: List[Int] = [0, 0]\n    ref e = xs[xs[0]]\n    xs[0] = 5\n    e = 7\n" ++
  "    print(xs[0], xs)\n"

#guard outcome indexOnce == some (.finished ["7 [7, 0]"])

private def unusedAfterPop : String :=
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n    ref r = xs[2]\n    _ = xs.pop()\n" ++
  "    print(len(xs))\n"

#guard outcome unusedAfterPop == some (.finished ["2"])

private def usedAfterPop : String :=
  "def main():\n    var xs: List[Int] = [1, 2, 3]\n    ref r = xs[2]\n    _ = xs.pop()\n    print(r)\n"

#guard rejection usedAfterPop matches some (.invalidatedReference _)

end MojoGrimoireTest.Soundness.RefOrigins
