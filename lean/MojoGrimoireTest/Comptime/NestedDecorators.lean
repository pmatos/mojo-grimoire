import MojoGrimoire.Driver.Main

/-!
Tests of the decorators of functions inside functions (#1819). The rule is checked by the
probes `nest_*` of `tests/sweep/small-forms/`; this is one test of each part of it, and each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.NestedDecorators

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

-- They are those of a function, and may name what is in scope.
#guard prints "def h(n: Int) -> Int:
    return n


def k[T: Writable](t: T):
    comptime K = 3
    var x = 1

    def g(n: Int) -> Int:
        return n

    @deprecated(use=h)
    def f(n: Int) -> Int:
        return n

    var y = 1
    print(f(4), x, y, g(2), t)


def main():
    k(1)
"
  ["4 1 1 2 1"]

-- An unknown name is an error, after those of the body.
#guard rejected "def main():
    var x = 4

    @foo
    def g(a: Int) {imm} -> Int:
        return a + x

    print(g(1))
" "unknownVariable" "main"
#guard rejected "def main():
    var x = 1
    @foo
    def f(n: Int) {imm x} -> Int:
        return \"a\"

    print(f(4) + x)
" "typeMismatch" "closure__c2.body"

-- A variable, the function itself and another declaration are errors of their own.
#guard rejected "def main():
    var x = 1
    @x
    def f(n: Int) {imm x} -> Int:
        return n

    print(f(4) + x)
" "valueAsType" "main"
#guard rejected "def main():
    var x = 1
    @f
    def f(n: Int) {imm x} -> Int:
        return n

    print(f(4) + x)
" "notCaptured" "main"
#guard rejected "def h(n: Int) -> Int:
    return n


def k[T: Writable](t: T):
    comptime K = 3
    var x = 1

    def g(n: Int) -> Int:
        return n

    @g
    def f(n: Int) -> Int:
        return n

    var y = 1
    print(f(4), x, y, g(2), t)


def main():
    k(1)
" "invalidDecorator" "k"

-- Two levels of inlining do not go together.
#guard rejected "def main():
    comptime l = InlineLevel.never

    @inline(l)
    @always_inline
    def f(n: Int):
        print(n)

    f(1)
" "invalidDecorator" "f__c1"

-- Before `pass` and `...` a decorator means nothing.
#guard prints "def main():
    var x = 1

    @foo
    pass

    print(x)
"
  ["1"]
#guard prints "def main():
    var x = 1

    @doc_hidden
    ...

    print(x)
"
  ["1"]

end MojoGrimoireTest.Comptime.NestedDecorators
