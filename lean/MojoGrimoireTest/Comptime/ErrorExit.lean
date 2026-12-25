import MojoGrimoire.Driver.Main

/-!
Tests of a `with` whose manager has an `__exit__` for errors with parameters in
brackets, or a static one (#1821). The rule is checked by the probes of
`tests/sweep/with/`; this is one test of each part of it. Each verdict is the
pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.ErrorExit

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

/-- A type of errors, and a manager `G` with the plain `__exit__` and the
declaration `more`. -/
private def manager (more : String) : String := "@fieldwise_init
struct A(Copyable, Writable):
    var n: Int
@fieldwise_init
struct B(Copyable, Writable):
    var n: Int
struct G(Movable):
    def __init__(out self):
        pass
    def __enter__(self):
        pass
    def __exit__(self):
        print(\"plain\")
" ++ more

/-- An `__exit__` for errors of the type `t`, with `params` in brackets. -/
private def exit (params t : String) (mark : String := "") : String := mark ++
  "    def __exit__" ++ params ++ "(" ++ (if mark.isEmpty then "self, " else "") ++ "e: " ++ t ++ ") -> Bool:
        print(\"error\")
        return True
"

/-- A program that raises an `A` in a `with G()`. -/
private def raises (more : String) : String := manager more ++ "def main() raises:
    with G():
        raise A(1)
    print(\"after\")
"

-- One that asks for nothing special takes the error, and the plain one any other way out.
#guard prints (raises (exit "[Q: AnyType]" "Q")) ["error", "after"]
#guard prints (raises (exit "[Q: Copyable & Movable]" "Q")) ["error", "after"]
#guard prints (manager (exit "[Q: AnyType]" "Q") ++ "def main() raises:
    with G():
        print(\"in\")
") ["in", "plain"]

-- Its parameter is the type of the error.
#guard prints (manager "    def __exit__[Q: Movable](self, e: Q) -> Bool:
        comptime if conforms_to(Q, Writable):
            print(\"text\")
        return True
" ++ "def main() raises:
    with G():
        raise A(1)
") ["text"]

-- One that asks for more is never called, and nor are two of them.
#guard result (raises (exit "[Q: Writable]" "Q")) matches .error "stopped"
#guard result (raises (exit "[Q: AnyType]" "Q" ++ exit "[Q: Copyable]" "Q")) matches .error "stopped"

-- One without parameters in brackets comes first.
#guard rejected (raises (exit "" "B" ++ exit "[Q: AnyType]" "Q")) "typeMismatch"

-- The type of the error must have what the bound asks for.
#guard rejected (raises (exit "[Q: ImplicitlyCopyable]" "Q")) "noMatchingMethod"

-- A type parameter has only what its bound promises.
#guard result (manager (exit "" "Error") ++ "trait Enters:
    def __enter__(self): ...
    def __exit__(self): ...
struct H(Enters):
    def __init__(out self):
        pass
    def __enter__(self):
        pass
    def __exit__(self):
        print(\"plain\")
" ++ exit "" "Error" ++ "def f[M: Enters](m: M) raises:
    with m:
        raise Error(\"x\")
def main():
    try:
        f(H())
    except e:
        print(\"got\", e)
") matches .ok ["plain", "got x"]

-- A static one would get the manager too.
#guard rejected (manager (exit "" "Error" "    @staticmethod\n") ++ "def main() raises:
    with G():
        print(\"in\")
") "noMatchingMethod"
#guard prints (manager (exit "" "Error" "    @staticmethod\n") ++ "def main():
    with G():
        print(\"in\")
") ["in", "plain"]

-- The default value of its error serves the plain way out.
#guard prints "struct G(Movable):
    def __init__(out self):
        pass
    def __enter__(self):
        pass
    def __exit__(self, e: Error = Error(\"none\")) -> Bool:
        print(\"exit\", e)
        return True
def main() raises:
    with G():
        print(\"in\")
    with G():
        raise Error(\"some\")
" ["in", "exit none", "exit some"]

end MojoGrimoireTest.Comptime.ErrorExit
