import MojoGrimoire.Driver.Main

/-!
Tests of the inline levels that a decorator computes, `@inline(e)`, of
conventions named as members, `abi(.c)`, of claims on constants with parameters,
and of stack traces (#2048). The rules are checked by the probes `inl_*`, `dot_*`,
`cw_*`, `w_*` and `st*` of `tests/sweep/`; these are one test of each part. Each
verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.Levels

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
    | _ => .error "stopped"

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

/-- A function that calls itself, with the decorator `d`, below the lines `before`. -/
private def loop (before d : String) : String := before ++ "
" ++ d ++ "
def f(n: Int) -> Int:
    if n == 0:
        return 0
    return f(n - 1)
def main():
    print(f(3))
"

-- The value of a level counts: an always inlined function may not reach itself.
#guard prints (loop "" "@inline(.never)") ["0"]
#guard prints (loop "comptime L = InlineLevel.never" "@inline(L)") ["0"]
#guard rejected (loop "comptime L = InlineLevel.always" "@inline(L)") "inlinedRecursion"
#guard rejected (loop "comptime D = True" "@inline(.always if D else .never)") "inlinedRecursion"
#guard prints (loop "comptime D = False" "@inline(.always if D else .never)") ["0"]
-- So it does beside another level, and only a level will do.
#guard rejected (loop "comptime L = InlineLevel.never" "@always_inline
@inline(L)") "invalidDecorator"
#guard rejected (loop "" "@inline(3)") "typeMismatch"
#guard rejected (loop "" "@inline(L)") "unknownVariable"
-- A struct has no such decorator.
#guard rejected "comptime L = InlineLevel.never
@inline(L)
struct S:
    pass
def main():
    print(1)
" "unknownVariable"
#guard rejected "def main():
    print(InlineLevel.never)
" "notPrintable"

/-- A program that makes a C function with the convention `c`. -/
private def convention (c : String) : String := "def f(n: Int) abi(" ++ c ++ ") -> Int:
    return n + 1
def main():
    var g: def(Int) thin abi(\"C\") -> Int = f
    print(g(1))
"

#guard ["\"C\"", ".c", "CallingConvention.c"].all fun c => prints (convention c) ["2"]
#guard rejected (convention ".mojo") "typeMismatch"
#guard rejected (convention ".C") "unknownAttribute"

/-- A program that uses the constant `M` with the argument `n`. -/
private def claimed (n : String) : String := "comptime M[a: Int]: Int where a > 0 where (a < 9, \"big\") = a
def main():
    print(M[" ++ n ++ "])
"

-- Every claim of a constant is asked for where it is used.
#guard prints (claimed "4") ["4"]
#guard ["0", "9"].all fun n => rejected (claimed n) "violatedConstraint"

-- No stack trace is recorded.
#guard prints "def main():
    try:
        raise Error(\"x\")
    except e:
        print(e.get_stack_trace(), e)
" ["None x"]
#guard rejected "def main():
    var e = Error(\"x\")
    print(e.stack_trace)
" "unknownAttribute"

end MojoGrimoireTest.Comptime.Levels
