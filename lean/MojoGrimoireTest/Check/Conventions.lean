import MojoGrimoire.Driver.Main

/-!
Tests of functions with the conventions of C, `abi("C")` (#1907). The rule is checked by the probes of
`tests/sweep/c-calls/`; this is one test of each part of it. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Check.Conventions

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax _) => .error "syntax"
  | .error (.outside _) => .error "outside"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "outside"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def gives (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

-- A function with the conventions of C is called as any other.
#guard prints "def f(x: Int) abi(\"C\") -> Int:
    return x
def main():
    print(f(3))
"
  ["3"]

-- Its type says so, and `thin` may come before or after.
#guard prints "def f(x: Int) abi(\"C\") -> Int:
    return x
def main():
    var g: def(Int) thin abi(\"C\") -> Int = f
    var h: def(Int) abi(\"C\") thin -> Int = g
    print(h(4))
"
  ["4"]

-- Only a type takes `thin` (`tests/parse/abi.cases.json`).
#guard gives "def f(x: Int) thin abi(\"C\") -> Int:
    return x
def main():
    print(f(3))
"
  "syntax"

-- It does not convert to the type without them, nor to one that may raise.
#guard gives "def f(x: Int) abi(\"C\") -> Int:
    return x
def main():
    var g: def(Int) thin -> Int = f
    print(g(1))
"
  "typeMismatch"

#guard gives "def f(x: Int) abi(\"C\") -> Int:
    return x
def main() raises:
    var g: def(Int) thin raises -> Int = f
    print(g(1))
"
  "typeMismatch"

-- Two functions that differ in nothing else are one declared twice.
#guard gives "def f(x: Int) abi(\"C\") -> Int:
    return x
def f(x: Int) -> Int:
    return x
def main():
    print(f(3))
"
  "duplicate"

-- It cannot raise.
#guard gives "def f(x: Int) abi(\"C\") -> Int:
    raise \"a\"
def main():
    print(f(3))
"
  "raisingCall"

-- `abi("Mojo")` is what a function has without it, and it may raise.
#guard prints "def f(x: Int) abi(\"Mojo\") raises -> Int:
    return x
def main() raises:
    print(f(3))
"
  ["3"]

-- Any other text is the first error of the signature.
#guard gives "def f(x: Nope) abi(\"X\") -> Int:
    return 1
def main():
    print(1)
"
  "typeMismatch"

-- A method gives what a trait requires only with the same conventions.
#guard gives "trait R:
    def m(self) abi(\"C\") -> Int: ...
struct S(R):
    def __init__(out self): pass
    def m(self) -> Int:
        return 3
def main():
    print(S().m())
"
  "traitConformance"

end MojoGrimoireTest.Check.Conventions
