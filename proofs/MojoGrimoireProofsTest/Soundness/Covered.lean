import MojoGrimoireProofs.Soundness.SourcePrograms
import MojoGrimoireProofsTest.Soundness.Fragments

/-! Which programs the main theorems of soundness cover: a test of each
condition, and programs that show that the theorems speak of some. -/

namespace MojoGrimoireTest.Soundness.Covered

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness MojoGrimoireTest.Soundness.Fragments

/-- The conditions of `PlainStructs`, each with its name and a test. -/
def plainTests (p : Program) : List (String × Bool) := [
  ("untupled", p.structs.all fun sd => !isTupleName sd.name),
  ("single", p.structs.all fun sd => sd.methods.all (!initName ·.name) && !(sd.fieldwiseInit && sd.init.isSome)),
  ("unmarkedFun", p.funs.all (·.params.all (·.name != frameMark.1))),
  ("unmarkedInit", p.structs.all (·.init.all (·.params.all (·.name != frameMark.1)))),
  ("oneFile", p.mark == ""),
  ("concrete", p.generics.isEmpty),
  ("noInits", p.structs.all fun sd => sd.copyInit.isNone && sd.moveInit.isNone),
  ("known", p.structs.all (·.fields.all fun d => match d.2 with
    | .struct s => (p.structs.find? (·.name == s)).isSome && !s.endsWith "}"
    | _ => true)),
  ("named", p.structs.all (!·.name.endsWith "}")),
  ("unheld", p.structs.all fun sd => (refOrigins p sd.name).isEmpty),
  ("bare", p.structs.all (·.fields.all (!holdsPointer ·.2))),
  ("available", p.funs.all (!isUnavailable p ·.name)),
  ("availableInit", p.structs.all fun sd => sd.init.all fun fd => !isUnavailable p (methodCallee sd.name fd.name))]

/-- The conditions of `SourceShape` beside `PlainStructs`. -/
def shapeTests (p : Program) : List (String × Bool) := [
  ("members", p.structs.all (!ownMembers ·.name)),
  ("fields", p.structs.all (·.fields.all (!isElementField ·.1))),
  ("funs", p.funs.all (sourceBlock p ·.body)),
  ("inits", p.structs.all (·.init.all fun fd => sourceBlock p fd.body && fd.params.all fun q => (findStruct p q.name).isNone)),
  ("errors", decide (PlainErrors p)),
  ("origins", decide (PlainOrigins p)),
  ("types", p.funs.all (·.params.all (ownType ·.ty))),
  ("initTypes", p.structs.all (·.init.all (·.params.all (ownType ·.ty))))]

theorem plain_of_tests {p : Program} (h : (plainTests p).all (·.2) = true) : PlainStructs p := by
  simp only [plainTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
    Option.all_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨untupled, single, unmarkedFun, unmarkedInit, oneFile, concrete, noInits, known, named, unheld, bare,
    available, availableInit⟩ := h
  refine ⟨untupled, fun sd mem k => ?_, unmarkedFun, fun sd mem fd is => unmarkedInit sd mem fd is, oneFile, concrete,
    noInits, fun sd mem f s field => ?_, named, unheld, bare, available, fun sd mem fd is => availableInit sd mem fd is⟩
  · obtain ⟨none, one⟩ := single sd mem
    have : sd.methods.find? (fun fd => initName fd.name && fd.name == overloadName "__init__" k) = Option.none :=
      List.find?_eq_none.mpr fun fd is => by simp [none fd is]
    simp only [StructDecl.variant, this, Bool.and_assoc, one, Bool.and_false, Bool.false_eq_true, ite_false]
  · have := known sd mem _ field
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at this
    exact ⟨this.1.choose, this.1.choose_spec, this.2⟩

/-- A program that passes the tests meets the conditions. -/
theorem shape_of_tests {p : Program} (h : (plainTests p ++ shapeTests p).all (·.2) = true) : SourceShape p := by
  rw [List.all_append, Bool.and_eq_true] at h
  have plain := plain_of_tests h.1
  replace h := h.2
  simp only [shapeTests, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
    Option.all_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨members, fields, funs, inits, errors, origins, types, initTypes⟩ := h
  exact ⟨plain, members, fields, funs, fun sd mem fd is => inits sd mem fd is, errors, origins, types,
    fun sd mem fd is => initTypes sd mem fd is⟩

/-- The conditions that `p` does not meet, `ends` the check of the ends of its values. -/
def missing (p : Program) : List String :=
  (plainTests p ++ shapeTests p ++ [("ends", Ended.program (elabProgram p))]).filterMap fun (n, b) => if b then none else some n

/-- Whether the main theorem of the fragment with the given name covers the
accepted source program `p`. -/
def covered (name : String) (p : Program) : Bool :=
  (registry.lookup name).any (· p) && (checkProgram p).isOk && (missing p).isEmpty

/-- What the tests evaluate is all that a main theorem asks of a program. -/
example (p : SourceProgram) (fragment : StructFunctions p.core)
    (shape : (plainTests p.core ++ shapeTests p.core).all (·.2) = true)
    (ends : Ended.program (elabProgram p.core) = true) (accepted : checkProgram p.core = .ok ()) (fuel : Nat) :
    Allowed (runMain (elaborateSource p).core fuel) :=
  soundStructFunctions p ⟨fragment, shape_of_tests shape, ends⟩ accepted fuel

/-- What `test` says of the program that `source` parses to; false when it does not parse. -/
private def parsed (source : String) (test : Program → Bool) : Bool :=
  match parse source with
  | .ok p => (SourceProgram.ofCore? p).isSome && test p
  | .error _ => false

private def counting : String :=
  "def main():\n    var i = 0\n    while i < 3:\n        print(i)\n        i += 1\n"

private def twice : String :=
  "def twice(x: Int) -> Int:\n    return x + x\n\n\ndef main():\n    print(twice(21))\n"

private def ownAbs : String :=
  "def abs(x: Int) -> Int:\n    if x < 0:\n        return -x\n    return x\n\n\ndef main():\n    print(abs(-3))\n"

private def elements : String :=
  "def main():\n    var xs: List[Int] = [10, 20, 30]\n    xs.append(40)\n    xs[1] = 21\n    print(len(xs), xs[0], xs[1])\n"

private def structArgument : String :=
  "@fieldwise_init\nstruct P(Copyable):\n    var x: Int\n\n\ndef f(p: P) -> Int:\n    return p.x\n\n\n" ++
  "def main():\n    print(f(P(3)))\n"

-- Each main theorem covers a program, so none of them is about nothing.
#guard parsed counting (covered "ScalarMain")
#guard parsed twice (covered "ScalarFunctions")
#guard parsed ownAbs (covered "ScalarFunctions")
#guard parsed elements (covered "ListFunctions")
#guard parsed elements (covered "ListFunctions.v2")
#guard parsed structArgument (covered "StructFunctions")
#guard parsed structArgument (covered "StructFunctions.v1")

/-- Whether `source` is accepted and in the fragment of scalar or of list
functions, and yet the theorems leave it out, for the conditions `names`. -/
private def leftOut (source : String) (names : List String) : Bool :=
  parsed source fun p => (inFragment "ScalarFunctions" source || inFragment "ListFunctions" source) &&
    (checkProgram p).isOk && missing p == names

-- Keyword arguments in another order, `try`, a conversion, a generic function and a named type of errors.
#guard leftOut
  "def f(a: Int, b: Int = 5) -> Int:\n    return a - b\n\n\ndef main():\n    print(f(b=f(a=1), a=f(b=2, a=3)))\n"
  ["funs", "ends"]
#guard leftOut
  "def main():\n    var x: Int\n    try:\n        x = 1\n    except:\n        pass\n    print(x)\n" ["funs", "ends"]
#guard leftOut "def main():\n    print(Int(True))\n" ["funs", "ends"]
#guard leftOut
  "trait K:\n    pass\n\n\ndef g[T: K]() -> Int:\n    return 1\n\n\ndef main():\n    print(2)\n" ["concrete"]
#guard leftOut "def f(s: Int) raises Int -> Int:\n    return s\n\n\ndef main():\n    print(2)\n" ["errors"]

end MojoGrimoireTest.Soundness.Covered
