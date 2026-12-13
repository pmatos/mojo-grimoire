import MojoGrimoire.Interp.Run
import MojoGrimoire.Check.Elaboration
import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoire.Parse.Infer

/-! Exclusivity of whole lists and of elements passed mutably. -/

namespace MojoGrimoireTest.Check.ListPassing

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The list may not be passed after its mutable element, even across a
copied argument. Neither the index nor the type of the elements matters. -/
example {prog : Program} {s out : State} {x f : Name} {v : VarState} {u t : Ty} {i : Expr}
    {sig : Signature} (found : s.vars.find? (·.name == x) = some v) (list : v.ty = .list u)
    (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (callee : callSig prog f = .ok sig)
    (params : sig.params = [⟨.mutable, "a", u⟩, ⟨.read, "b", .int⟩, ⟨.read, "c", .list u⟩]) :
    (checkExprAs prog false (.call f [.place (.index (.var x) i), .int 3, .place (.var x)])).run s ≠
      .ok (t, out) := by
  intro ok
  have apart := checkExprAs_listArgumentsApart callee ok
  rw [params] at apart
  rw [List.zip_cons_cons, List.pairwise_cons] at apart
  have bad := apart.1 (.place (.var x), ⟨.read, "c", .list u⟩) (by simp) x
    (.element found list plain) (.root found list plain (.inl rfl))
  cases bad.1

/-- Check the source, then check its elaboration again before running it.
A failure to parse or recheck cannot count as an exclusivity error. -/
private def call (params body args : String) (extra : String := "") : Option MojoGrimoire.Interp.Outcome := do
  let source := s!"def f({params}):\n    {body}\n\ndef main():\n    var xs: List[Int] = [10, 20]\n" ++
    extra ++ s!"    f({args})\n    print(xs[0], len(xs))\n"
  let p ← (parse source).toOption
  let s ← SourceProgram.ofCore? p
  match checkSource s with
  | .error r => return .rejected r
  | .ok ir =>
    let _ ← (checkElaborated ir).toOption
    return MojoGrimoire.Interp.runMain ir.core 10000

private def ys := "    var ys: List[Int] = [30, 40]\n"

-- The reference compiler (1.3.0.dev2026111905) gives these outputs too.
#guard call "a: List[Int], b: List[Int]" "print(a[0], b[1])" "xs, xs" ==
  some (.finished ["10 20", "10 2"])
#guard call "mut a: Int" "a += 1" "xs[0]" == some (.finished ["11 2"])
#guard call "mut a: List[Int], mut b: Int" "a.append(b)\n    b += 1" "xs, ys[1]" ys ==
  some (.finished ["10 3"])
#guard call "mut a: Int, b: Int, mut c: Int" "a += b\n    c += 2" "xs[0], 3, ys[1]" ys ==
  some (.finished ["13 2"])

-- A read of an Int element is copied, even beside a mutable element.
#guard call "mut a: Int, b: Int" "a += b" "xs[0], xs[1]" == some (.finished ["30 2"])

private def clash (params body args : String) : Option Place := do
  let .rejected r ← call params body args | none
  guard (r.decl == "main")
  let .argumentExclusivity p := r.error | none
  return p

-- The compiler also rejects the two whole-list orders, the two mutable
-- list and element orders, and two mutable elements at different indices.
#guard clash "mut a: List[Int], b: List[Int]" "a.append(b[0])" "xs, xs" == some (.var "xs")
#guard clash "a: List[Int], mut b: List[Int]" "b.append(a[0])" "xs, xs" == some (.var "xs")
#guard clash "mut a: List[Int], mut b: Int" "a.append(b)\n    b += 1" "xs, xs[1]" == some (.var "xs")
#guard clash "mut a: Int, mut b: List[Int]" "a += 1\n    b.append(a)" "xs[0], xs" ==
  some (.index (.var "xs") (.int 0))
#guard clash "mut a: Int, mut b: Int" "a += 1\n    b += 2" "xs[0], xs[1]" ==
  some (.index (.var "xs") (.int 0))
#guard clash "mut a: Int, b: Int, mut c: Int" "a += b\n    c += 2" "xs[0], 3, xs[1]" ==
  some (.index (.var "xs") (.int 0))

-- D-0017. In both orders the compiler accepts the call and prints 10
-- inside f at the default optimization level, 11 at -O0.
#guard clash "mut a: Int, b: List[Int]" "a += 1\n    print(b[0])" "xs[0], xs" ==
  some (.index (.var "xs") (.int 0))
#guard clash "b: List[Int], mut a: Int" "a += 1\n    print(b[0])" "xs, xs[0]" ==
  some (.index (.var "xs") (.int 0))

end MojoGrimoireTest.Check.ListPassing
