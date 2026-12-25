import MojoGrimoire.Driver.Main
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of the rare forms of the accepted syntax (#1600): lines that mean
nothing, chains with elements and tuples, names in backticks and decorators
that are expressions. Each expected outcome is the compiler's (the pinned
nightly), recorded for the same programs in `tests/sweep/syntax-forms`. Each
program is read back from its printed text too.
-/

namespace MojoGrimoireTest.Parse.SyntaxForms

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Print

/-- What the program of the lines `ls` prints, or the class of its error, if it is
the same when read back from its printed text. -/
private def result (ls : List String) : Option (List String ⊕ String) := do
  let text := "\n".intercalate ls ++ "\n"
  let raw ← (parseRaw text).toOption
  guard raw.roundTrips
  match readProgram text with
  | .error (.rejected r) => some (.inr (MojoGrimoire.Driver.CheckError.className r.error))
  | .error _ => none
  | .ok prog =>
    match checkProgram prog with
    | .error e => some (.inr (MojoGrimoire.Driver.CheckError.className e.error))
    | .ok _ => match run prog 100000 with
      | .finished out => some (.inl out)
      | _ => none

/-- Whether the program whose `main` has the lines `ls`, after the lines `before`,
prints `out`. -/
private def prints (ls out : List String) (before : List String := []) : Bool :=
  result (before ++ "def main():" :: ls.map ("    " ++ ·)) == some (.inl out)

/-- Whether the program whose `main` has the lines `ls`, after the lines `before`, has
an error of the class `c`. -/
private def rejects (ls : List String) (c : String) (before : List String := []) : Bool :=
  result (before ++ "def main():" :: ls.map ("    " ++ ·)) == some (.inr c)

/-- A function that prints its argument. -/
private def g : List String := ["def g(i: Int) -> Int:", "    print(\"g\", i)", "    return i"]

-- The value of an element in a chain is the element, and the indices come first.
#guard prints ["var xs = [1, 2]", "var a = xs[0] = 5", "print(a, xs[0])"] ["5 5"]
#guard prints ["var xs = [1, 2]", "var a = 0", "a = xs[g(1)] = g(7)", "print(a, xs[1])"] ["g 1", "g 7", "7 7"] g
#guard prints ["var xs = [1, 2]", "var ys = [1, 2]", "ys[g(0)] = xs[g(1)] = g(7)", "print(ys[0], xs[1])"]
  ["g 0", "g 1", "g 7", "7 7"] g
#guard prints ["var xs = [1, 2]", "var i = 0", "var ys = [3, 4]", "ys[i] = i = 1", "print(ys[0], ys[1], i)"] ["1 4 1"]

-- That of `_` is the value itself, and that of a tuple is none.
#guard prints ["var a = 1", "a = _ = 3", "print(a)"] ["3"]
#guard rejects ["var a = 1.5", "a = _ = 3", "print(a)"] "typeMismatch"
#guard rejects ["var a = 1.5", "a = _: Int = 3", "print(a)"] "typeMismatch"
#guard rejects ["var a = 1", "var b = 2", "var c = (a, b) = (5, 6)"] "uninitializedUse"

-- A type alone asks that the place can change.
#guard prints ["var x = [1]", "x[0]: Int", "print(1)"] ["1"]
#guard rejects ["f(2)"] "unknownVariable" ["def f(x: Int):", "    x: nosuch"]

-- A target of `for` that is no place, after the names in it.
#guard rejects ["var y = 1", "for y + 1 in range(2):", "    print(nosuch)"] "immutablePlace"
#guard rejects ["for (g(1)) in range(2):", "    pass"] "immutablePlace" g
#guard rejects ["for nosuch + 1 in range(2):", "    print(1)"] "unknownVariable"

-- `var` between two operands, after their names.
#guard rejects ["var x = 1", "print(x + 1 var nosuch * 2)"] "unknownVariable"

-- A parameter without a type is an error of the signature, in its turn.
#guard rejects ["print(1)"] "invalidType" ["def f(a):", "    pass"]
#guard rejects ["print(1)"] "invalidType" ["def f(var **a):", "    pass"]

-- Any text in backticks is a name, also that of a struct.
#guard prints ["print(`S T`(3).x)"] ["3"] ["@fieldwise_init", "struct `S T`:", "    var x: Int"]

-- Several indices with a slice among them.
#guard rejects ["var xs = [1, 2, 3]", "print(xs[0:2, 1])"] "noMatchingMethod"

/-- A struct after the decorator `d`, and what is declared before it. -/
private def decorated (d : String) : List String :=
  ["comptime C = 3", "@fieldwise_init", "struct Q:", "    var x: Int", d, "struct S1:", "    var n: Int"]

-- A decorator that is an expression has the first error in it, or is none that is known.
#guard rejects ["print(1)"] "unknownAttribute" (decorated "@Q.y")
#guard rejects ["print(1)"] "unknownVariable" (decorated "@(nosuch + 1)")
#guard rejects ["print(1)"] "invalidDecorator" (decorated "@(0.5)")
#guard rejects ["print(1)"] "invalidDecorator" (decorated "@C")
#guard rejects ["print(1)"] "missingMethod" (decorated "@\"a\"()")
#guard rejects ["print(1)"] "noMatchingInit" (decorated "@Q()")
#guard rejects ["print(1)"] "typeMismatch" (g ++ decorated "@g(\"a\")")

-- The decorators before `pass`, a docstring after a constant and a `;` at file scope
-- change nothing.
#guard prints ["print(C)"] ["3"] ["@nosuch", "pass", "comptime C = 3", "\"\"\"A text.\"\"\""]
#guard prints ["print(C)"] ["3"] ["comptime C = 3; pass"]

-- `...` is a value of its own type, but a statement at the start of a line.
#guard prints ["var x = ...", "var y = [x, ...]", "...", "print(len(y))"] ["2"]
#guard rejects ["print(...)"] "notPrintable"
#guard rejects ["_ = ... == ..."] "missingMethod"
#guard rejects ["var n: Int = ..."] "typeMismatch"
#guard rejects ["var x = ...", "x.f()"] "unknownAttribute"

/-- Whether the text of the lines `ls` has a `raise` outside every function as its first error. -/
private def raisesOutside (ls : List String) : Bool :=
  match readProgram ("\n".intercalate (ls ++ ["", "def main():", "    print(1)", ""])) with
  | .error (.rejected r) => r.error == .raisingCall
  | _ => false

-- It comes before the errors of all bodies at file scope, and in turn in a type.
#guard raisesOutside ["raise"]
#guard raisesOutside ["def f():", "    var x = = 1", "raise nosuch"]
#guard raisesOutside ["struct S:", "    raise 1 1"]
#guard raisesOutside ["struct S:", "    var x: nosuch", "    raise"]
#guard !raisesOutside ["def f(x: nosuch):", "    pass", "struct S:", "    raise"]
#guard !raisesOutside ["raise 1 +"]
#guard !raisesOutside ["@inline", "raise"]

end MojoGrimoireTest.Parse.SyntaxForms
