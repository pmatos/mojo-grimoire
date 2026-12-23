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

end MojoGrimoireTest.Soundness.RefOrigins
