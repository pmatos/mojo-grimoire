import MojoGrimoire.Driver.Main

/-!
Tests of typed errors (#1918): which handler takes an error, what it converts
to, and what the handlers see. The rule is checked by the probes of
`tests/sweep/typed-errors/`; this is one test of each part of it. Each verdict
is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.TypedErrors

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

/-- Two types of errors, and a function that raises each. -/
private def structs : String := "@fieldwise_init
struct A(Copyable, Writable):
    var n: Int
@fieldwise_init
struct B(Copyable, Writable):
    var n: Int
def fa(k: Int) raises A:
    if k > 0:
        raise A(k)
def fb(k: Int) raises B:
    if k > 0:
        raise B(k)
"

-- Each error goes to the first handler of its type or of one that it converts
-- to.
#guard prints (structs ++ "def main():
    for k in range(3):
        try:
            fa(k - 1)
            fb(1 - k)
        except B as e:
            print(\"B\", e.n)
        except Error as e:
            print(\"Error\", e)
")
  ["B 1", "Error A(n=1)"]

-- An error converts where it leaves the function, once the variables have died.
#guard prints (structs ++ "struct W(Movable):
    var n: Int
    @implicit
    def __init__(out self, e: A):
        print(\"W from\", e.n)
        self.n = e.n + 10
    def __deinit__(deinit self):
        print(\"del W\", self.n)
def g() raises W:
    var w = W(A(5))
    fa(1)
    print(w.n)
def main():
    try:
        g()
    except as e:
        print(\"W\", e.n)
")
  ["W from 5", "del W 15", "W from 1", "W 11", "del W 11"]

-- Errors of two types that do not convert to each other are an `Error` in the
-- handler for the rest.
#guard prints (structs ++ "def main():
    try:
        fa(1)
        fb(2)
    except as e:
        print(e)
")
  ["A(n=1)"]

-- So it has none of their fields.
#guard rejected (structs ++ "def main():
    try:
        fa(1)
        fb(2)
    except as e:
        print(e.n)
") "unknownAttribute"

-- There is no common type when one of them cannot be written.
#guard rejected (structs ++ "@fieldwise_init
struct U(Movable):
    var n: Int
def fu() raises U:
    raise U(1)
def main():
    try:
        fa(1)
        fu()
    except:
        print(\"x\")
") "noCommonError"

-- A type that no handler takes is an error, also in a function that raises.
#guard rejected (structs ++ "def g() raises:
    try:
        fa(1)
    except B:
        print(\"b\")
def main():
    print(\"m\")
") "unhandledError"

-- The type errors of the handlers come before a type without a handler, and
-- those of the `else` after it.
#guard rejected (structs ++ "def main():
    try:
        fa(1)
    except B:
        print(nope)
") "unknownVariable"

#guard rejected (structs ++ "def main():
    try:
        fa(1)
    except B:
        print(\"b\")
    else:
        print(nope)
") "unhandledError"

-- An error that a function passes on converts to the type that it raises.
#guard rejected (structs ++ "def g() raises B:
    fa(1)
def main():
    print(\"m\")
") "typeMismatch"

-- `raises Never` is a function that does not raise.
#guard prints (structs ++ "def g() raises Never -> Int:
    return 3
def main():
    print(g())
")
  ["3"]

-- A bare `raise` raises the variable of the handler as it is then.
#guard prints (structs ++ "def g() raises A:
    try:
        fa(1)
    except as e:
        e.n += 1
        raise
def main():
    try:
        g()
    except as e:
        print(\"A\", e.n)
")
  ["A 2"]

-- The first error of a type is made in place, and each later one moves.
#guard prints (structs ++ "struct V(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __init__(out self, *, deinit move: Self):
        print(\"move\", move.n)
        self.n = move.n
def main():
    for k in range(2):
        try:
            if k == 0:
                raise V(1)
            raise V(2)
        except as e:
            print(\"V\", e.n)
")
  ["V 1", "move 2", "V 2"]

-- A handler that no error reaches has no error, and no variable has a value
-- there.
#guard rejected (structs ++ "def main():
    try:
        fa(1)
    except A:
        print(\"a\")
    except B as e:
        print(e.n)
") "uninitializedUse"

#guard rejected (structs ++ "def main():
    var s = [1, 2]
    try:
        fa(1)
    except A:
        print(\"a\")
    except B:
        print(len(s))
") "uninitializedUse"

-- What it makes itself has a value up to the next point where two ways meet, so in
-- a branch, and not after one.
private def unreached (body : String) : String := structs ++ "def main():
    try:
        fa(1)
    except A:
        print(\"a\")
    except B:
        var s = [1, 2]
" ++ body
#guard prints (unreached "        if len(s) > 1:
            print(len(s))
") ["a"]
#guard rejected (unreached "        if len(s) > 1:
            return
        print(len(s))
") "uninitializedUse"
#guard rejected (unreached "        try:
            print(1)
        finally:
            print(len(s))
        print(len(s))
") "uninitializedUse"

-- When the body raises nothing at all, a use of the error is accepted.
#guard prints (structs ++ "def main():
    try:
        print(\"body\")
    except B as e:
        print(e.n)
")
  ["body"]

-- What such a handler makes lasts up to the next loop.
#guard rejected (structs ++ "def main():
    try:
        fa(1)
    except A:
        print(\"a\")
    except B:
        var i = 0
        while i < 3:
            i += 1
") "uninitializedUse"

-- An error cannot wait there for a cleanup, and neither can a result in a
-- function that raises.
#guard rejected (structs ++ "def g() raises A:
    try:
        fa(1)
    except A:
        print(\"a\")
    except B:
        raise A(2)
    finally:
        print(\"fin\")
def main():
    print(\"m\")
") "uninitializedUse"

#guard rejected (structs ++ "def g() raises -> Int:
    try:
        fa(1)
    except A:
        print(\"a\")
    except B:
        return 1
    finally:
        print(\"fin\")
    return 2
def main():
    print(\"m\")
") "uninitializedAtExit"

#guard prints (structs ++ "def g() -> Int:
    try:
        fa(1)
    except A:
        print(\"a\")
    except B:
        return 1
    finally:
        print(\"fin\")
    return 2
def main():
    print(g())
")
  ["a", "fin", "2"]

-- Each handler starts from what the errors of its own types leave.
#guard prints (structs ++ "def main():
    var x: Int
    try:
        fa(0)
        x = 1
        fb(2)
    except A:
        x = 2
    except B:
        x += 5
    print(x)
")
  ["6"]

-- A `try` with only a `finally` keeps the types apart.
#guard prints (structs ++ "def main():
    try:
        try:
            fa(0)
            fb(2)
        finally:
            print(\"fin\")
    except A:
        print(\"a\")
    except B as e:
        print(\"b\", e.n)
")
  ["fin", "b 2"]

-- A variable that the raising call would have given a value has none to destroy.
#guard prints (structs ++ "def h() raises A -> List[Int]:
    raise A(1)
def main():
    try:
        var x = h()
    except as e:
        print(e.n)
")
  ["1"]

-- A name that no struct has, or that a variable hides, names the error.
#guard prints (structs ++ "def main():
    var B = 3
    try:
        fa(1)
    except B:
        print(B.n)
")
  ["1"]

-- A destructor may not raise.
#guard rejected (structs ++ "struct D:
    def __init__(out self):
        pass
    def __deinit__(deinit self) raises:
        pass
def main():
    print(\"m\")
") "invalidReturn"

-- A converted error that nothing reads dies before the one that it was made from.
def loud := "@fieldwise_init
struct M(Movable):
    var n: Int
    def __deinit__(deinit self):
        print(\"m\", self.n)
struct L(Movable):
    var n: Int
    @implicit
    def __init__(out self, a: M):
        self.n = a.n
    def __deinit__(deinit self):
        print(\"l\", self.n)
def f() raises M:
    raise M(1)
"

#guard prints (loud ++ "def main():
    try:
        f()
    except L:
        print(\"h\")
")
  ["l 1", "m 1", "h"]

#guard prints (loud ++ "def main():
    try:
        f()
    except L as x:
        print(\"h\", x.n)
")
  ["m 1", "h 1", "l 1"]

-- The error of a handler comes before a handler that no error reaches.
#guard rejected "def main():
    try:
        raise Error(\"a\")
    except Error:
        raise Error(\"b\")
    except:
        print(1)
" "raisingCall"

-- Parentheses around a type change nothing. The name of the error has none,
-- and a type that is no plain name needs `as`.
private def handler (head : String) : String := "@fieldwise_init
struct One(Copyable):
    var n: Int
@fieldwise_init
struct Of[T: Copyable & Deinitable](Copyable):
    var n: Int
def f() raises One:
    raise One(1)
def main():
    try:
        f()
    except " ++ head ++ ":
        print(2)
"
#guard ["One", "(One)", "((One))", "One as e", "(One) as e", "e", "as e"].all fun h =>
  prints (handler h) ["2"]
#guard ["(e)", "()", "3", "(One, Error)", "Of[Int]", "(Of[Int])", "(Int)"].all fun h =>
  match parseSubset (handler h) with
  | .error (.syntax e) => e.line == 12
  | _ => false
#guard rejected (handler "(One, Error) as e") "valueAsType"
#guard rejected (handler "(Of[Int]) as e") "unhandledError"

end MojoGrimoireTest.Parse.TypedErrors
