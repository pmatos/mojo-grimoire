import MojoGrimoire.Driver.Main

/-!
Tests of what closures refer to and return, and of the decorators of a function
inside another (#937): one of each part of the rule that the probes `rf_*`,
`ru_*`, `rl_*`, `er_*`, `bv_*`, `outf_*` and `dn_*` of `tests/sweep/closures/` and
`tests/sweep/closures-types/` check. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.ClosureReferences

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

-- A reference to a captured variable leads to the variable, whatever its type.
#guard prints "def main():
    var x = 1
    def f() {mut x} -> ref[x] Int:
        return x
    ref r = f()
    r = 2
    print(x, r)
"
  ["2 2"]

-- One that the list names by `imm` cannot be changed.
#guard rejected "def main():
    var x = 1
    def f() {imm x} -> ref[x] Int:
        return x
    f() = 2
    print(x)
"
  "immutablePlace" "main"

-- A closure whose default is `imm` has no variable to return.
#guard rejected "def main():
    var x = 1
    def f() {imm} -> ref[x] Int:
        return x
    print(x)
"
  "escapingReference" "closure__c1.body"

-- Nor has one that does not capture it.
#guard rejected "def main():
    var x = 1
    var y = 2
    def f() {mut y} -> ref[x] Int:
        return y
    print(f())
"
  "escapingReference" "closure__c1.body"

-- It returns the variable of the function around the outer closure.
#guard prints "def main():
    var x = 1
    def f() {mut x} -> ref[x] Int:
        return x
    def g() {mut f, mut x} -> ref[x] Int:
        return f()
    g() += 1
    print(x)
"
  ["2"]

-- The result of a `lambda` is a value.
#guard rejected "def main():
    var x = 1
    var f = lambda() {mut x} -> ref[x] Int: x
    print(f())
"
  "typeMismatch" "main"

-- A parameter passed by value has no place that a closure could refer to.
#guard rejected "def g(x: Int):
    def f() {ref}:
        print(x)
    f()

def main():
    g(3)
"
  "immutablePlace" "before__c1"

-- One of a type parameter is a place.
#guard prints "def g[S: AnyType & Writable](x: S):
    def f() {ref x}:
        print(x)
    f()

def main():
    g(3)
"
  ["3"]

-- A captured error is copied as any other value is.
#guard prints "def main():
    try:
        raise Error(\"boom\")
    except e:
        def f() {var e}:
            print(e)
        f()
"
  ["boom"]

-- A captured reference is a value of its own type, which is not that of the variable.
#guard prints "def h(a: Int) -> Int:
    return a

def main():
    var x = 1
    def g() {imm}:
        print(x)
    var y = g.x
    print(1)
    g()
"
  ["1", "1"]

-- It has no operators.
#guard rejected "def h(a: Int) -> Int:
    return a

def main():
    var x = 1
    def g() {imm}:
        print(x)
    var y = g.x + 1
    print(y)
    g()
"
  "missingMethod" "main"

-- One that is declared `raises` returns no reference, whatever it raises.
#guard rejected "def main():
    var x = 1
    def g() raises Never {mut x} -> ref[x] Int:
        return x
    print(1)
"
  "typeMismatch" "closure__c2.body"

-- A function that captures nothing returns one.
#guard prints "def main() raises:
    var x = String('a')
    def g(mut a: String) raises -> ref[a] String:
        return a
    g(x) = String('b')
    print(x)
"
  ["b"]

-- A function inside another takes the decorators of a function.
#guard prints "def main():
    for i in range(2):
        @always_inline
        def g(a: Int) {imm i} -> Int:
            return a + i
        print(g(1))
"
  ["1", "2"]

-- It is no method.
#guard rejected "def main():
    var x = 4
    @staticmethod
    def g(a: Int) {imm} -> Int:
        return a + x
    print(g(1))
"
  "invalidDecorator" "closure__c1.__call__"

end MojoGrimoireTest.Comptime.ClosureReferences
