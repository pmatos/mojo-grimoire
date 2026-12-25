import MojoGrimoire.Driver.Main

/-!
Tests of function types that name the type of their errors, `def() raises E`
(#1918): which functions fit one, what a type parameter for the errors stands
for, and what a call of such a value may raise. The rule is checked by the
probes `function_types_*` of `tests/sweep/typed-errors/`; this is one test of
each part of it. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.RaisingTypes

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error s!"syntax: {e.message}"
  | .error (.outside o) => .error s!"outside: {o.message}"
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

/-- A type of errors, a function that raises it, one that raises `Error`, one that
raises `Never` and one that does not raise. -/
private def functions : String := "@fieldwise_init
struct A(Copyable, Writable):
    var n: Int
def fa(k: Int) raises A -> Int:
    if k < 0:
        raise A(k)
    return k
def fe(k: Int) raises -> Int:
    return k
def fn_(k: Int) raises Never -> Int:
    return k
def fp(k: Int) -> Int:
    return k + 10
"

/-- A program that gives the function `f` to one with the parameter `param`. -/
private def given (param f : String) : String :=
  functions ++ s!"def use{param} -> Int:
    try:
        return g(-1)
    except e:
        return e.n * 5
def main():
    print(use({f}))
"

private def thin : String := "(g: def(Int) raises A thin -> Int)"

private def bound : String := "[G: def(Int) raises A -> Int](g: G)"

-- A function fits that raises the same type, or that does not raise.
#guard [thin, bound].all fun p => prints (given p "fa") ["-5"] && prints (given p "fp") ["9"]

-- No other does: `Error` does not convert, and `Never` is a type of its own.
#guard [thin, bound].all fun p => ["fe", "fn_"].all fun f => rejected (given p f) "typeMismatch"

-- A type parameter takes the type of the errors, through the bound of another too.
#guard ["[Q: AnyType](g: def(Int) raises Q thin -> Int)", "[Q: AnyType, G: def(Int) raises Q -> Int](g: G)",
    "[Q: AnyType](g: Some[def(Int) raises Q -> Int])"].all fun p =>
  prints (functions ++ s!"def use{p} raises Q -> Int:
    return g(-1)
def main():
    print(use(fp))
    try:
        print(use(fa))
    except e:
        print(e.n)
") ["9", "-1"]

-- A variable that holds a function has no function trait, and two functions are no
-- values of one type parameter.
#guard ["var h = fp
    print(use(h, h))", "print(use(fp, fq))"].all fun body => rejected (functions ++ s!"def fq(k: Int) -> Int:
    return k
def use[G: def(Int) -> Int](g: G, h: G) -> Int:
    return g(1) + h(2)
def main():
    {body}
") "typeMismatch"

-- An error that leaves needs a place.
#guard rejected (functions ++ s!"def use{thin} -> Int:
    return g(-1)
def main():
    print(use(fa))
") "raisingCall"

-- A function inside another names the type before what it captures.
#guard prints (functions ++ "def main():
    var k = 4
    def h(n: Int) raises A {imm k} -> Int:
        raise A(n + k)
    try:
        print(h(1))
    except e:
        print(e.n)
") ["5"]

-- A method named as a value, in a program with a constant.
#guard prints (functions ++ "comptime K = 2
struct S:
    @staticmethod
    def f(n: Int) raises A -> Int:
        raise A(n)
def use(g: def(Int) raises A thin -> Int) raises A -> Int:
    return g(K)
def main():
    try:
        print(use(S.f))
    except e:
        print(e)
") ["A(n=2)"]

end MojoGrimoireTest.Parse.RaisingTypes
