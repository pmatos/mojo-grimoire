import MojoGrimoire.Driver.Main
import MojoGrimoireTest.SourceText

/-!
Tests of names that are no plain values, the functions that a trait asks for and those of the
library, and of what a number and an optional value are made of (#2057, #1946,
#2052). The rules are checked by the probes `fm_*`, `ln_*`, `nv_*` and `ob_*` of
`tests/sweep/`; this is one test of each part. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Comptime.AskedFunctions

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver
open MojoGrimoireTest.SourceText

-- A function that a trait asks for is called, and is no value.
#guard rejected "trait D:
    comptime j: def(Int) thin -> Int
def g[X: D]() -> Int:
    comptime h = X.j
    return 1
def main():
    print(1)
" "unexpectedKeyword"
#guard prints "trait D:
    comptime j: def(Int) thin -> Int
def dbl(n: Int) -> Int:
    return n * 2
struct A(D):
    comptime j = dbl
def main():
    comptime h = A.j
    print(h(4), A.j(5))
" ["8 10"]
-- The names of the library's functions, declared once or several times.
#guard prints "from std.reflection import get_function_name
from std.math import sqrt
def main():
    print(get_function_name[sqrt](), get_function_name[print]())
" ["sqrt print"]
#guard rejected "from std.reflection import get_function_name
def main():
    print(get_function_name[range]())
" "ambiguousCall"
#guard rejected "from std.reflection import get_function_name
def q[a: Int](): pass
def main():
    print(get_function_name[q[1, 2]]())
" "arityMismatch"
-- More values than lanes.
#guard prints "def main():
    print(Int8(3, 4), SIMD[DType.int8, 2](1, 2, 3))
" ["3 [1, 2]"]
-- Braces and an optional value.
#guard prints "def main():
    var o: Optional[Int] = {3}
    print(o.value())
" ["3"]
#guard rejected "def f(x: Optional[Dict[Int, Int]]) -> Int:
    return 1
def main():
    print(f({1: 2}))
" "noMatchingInit"

end MojoGrimoireTest.Comptime.AskedFunctions
