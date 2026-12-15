import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the references into an element of a list inside an array, once
the array is subscripted (#282, #1395). An array's `__getitem__` takes
`self` by `ref`, which promises read-only access, so a subscript changes
nothing: a `ref` binding, or an operand located before a later operand
subscripts the array, stays valid. A literal is built from its elements
once every operand of its operation is evaluated, so its elements are
read then, and a later operand that changes a list invalidates them.
Each verdict and output is the pinned compiler's for the program, probed
on the nightly 1.4.0.dev2026121305 where the comments name #1395, and on
1.3.0.dev2026111905 otherwise.
-/

namespace MojoGrimoireTest.Parse.ArraySubscripts

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations the programs share: `T` holds an array of lists, with
a method that takes `self` `read`, and the functions take such an array
`read`, two values, or such an array `read` or `mut`, which they return
by reference. -/
private def lib : List String := [
  "@fieldwise_init",
  "struct T(Movable):",
  "    var a: Array[List[Int], 1]",
  "    def rs(self):",
  "        print(self.a[0][0], self.a[0])",
  "",
  "def rd(v: Array[List[Int], 1]):",
  "    print(v[0][0], v[0])",
  "",
  "def rdAlias(v: Array[List[Int], 1]):",
  "    ref e = v",
  "    print(e[0][0], e[0])",
  "",
  "def two(x: Int, y: List[Int]):",
  "    print(x, y)",
  "",
  "def pair(a: List[Int], b: List[Int]):",
  "    print(a, b)",
  "",
  "def firstRead(a: Array[List[Int], 1]) -> ref [a] Array[List[Int], 1]:",
  "    return a",
  "",
  "def firstMut(mut a: Array[List[Int], 1]) -> ref [a] Array[List[Int], 1]:",
  "    return a",
  "",
  "def pairOwned(a: List[Int], var b: List[Int]):",
  "    print(a, b)",
  "",
  "def takeList(var b: List[Int]) -> Int:",
  "    return len(b)",
  ""]

/-- The program of `lib`, the declarations `extra` and a `main` that starts
with the variables every test uses, then runs `body`. -/
private def progWith (extra body : List String) : List String :=
  lib ++ extra ++ "def main():" :: ([
    "var v: Array[List[Int], 1] = [[1]]",
    "var u: Array[List[List[Int]], 1] = [[[1]]]",
    "var z: List[Array[List[Int], 1]] = [[[1]]]",
    "var aa: Array[Array[Int, 1], 1] = [[1]]",
    "var w: List[Int] = [1, 2]",
    "var t = T([[1]])",
    "var x = 1",
    "var v2: Array[List[Int], 2] = [[1], [2]]"] ++ body).map ("    " ++ ·)

/-- Parses and runs the program of `extra` and `body`; a syntax error gives
`none`. -/
private def runWith (extra body : List String) : Option Outcome :=
  match parse ("\n".intercalate (progWith extra body)) with
  | .ok p => some (run p 100000)
  | .error _ => none

/-- The program of `body` alone. -/
private def runBody := runWith []

/-- Whether the program of `extra` and `body` is rejected in `where_` as
the use of an invalidated reference. -/
private def staleIn (where_ : String) (extra body : List String) : Bool :=
  match runWith extra body with
  | some (.rejected ⟨w, .invalidatedReference _⟩) => w == where_
  | _ => false

private def stale := staleIn "main" []

private def prints (body : List String) (out : List String) : Bool :=
  runBody body == some (.finished out)

-- An operand located before a later operand subscripts the array stays
-- valid (#1395).
#guard prints ["print(v[0][0], v[0])"] ["1 [1]"]
#guard prints ["print(v[0][0], len(v[0]))"] ["1 1"]
#guard prints ["print(v[0][0] == len(v[0]))"] ["True"]
#guard prints ["print(v[0][0] < v[0][0])"] ["False"]
#guard prints ["var y = v[0][0] + v[0][0]"] []
#guard prints ["print(v[0][0], v[0][0] + 1)"] ["1 2"]
#guard prints ["print(v[0][0], v[0].copy())"] ["1 [1]"]
#guard prints ["print(v[0][0], v[0] == v[0])"] ["1 True"]
#guard prints ["two(v[0][0], v[0])"] ["1 [1]"]
#guard prints ["print(t.a[0][0], t.a[0])"] ["1 [1]"]
#guard prints ["print(u[0][0][0], u[0])", "print(1)"] ["1 [[1]]", "1"]
#guard prints ["print(u[0][0][0], u[0][0])"] ["1 [1]"]
#guard prints ["print(z[0][0][0], z[0][0])"] ["1 [1]"]
-- The receiver and the base of a subscript are located first too.
#guard prints ["u[0][0].append(u[0][0][0])"] []
#guard prints ["print(u[0][0][u[0][0][0] - 1])"] ["1"]
-- Through a reference to the array, or to its element.
#guard prints ["ref e = v", "print(e[0][0], e[0])"] ["1 [1]"]
#guard prints ["ref e = v[0]", "print(e[0], v[0])"] ["1 [1]"]
-- Through a place reached through `p^`, when the later subscript is not.
#guard prints ["print(t^.a[0][0], t.a[0])"] ["1 [1]"]
-- A `ref` binding, used after a later statement subscripts the array.
#guard prints ["ref r = v[0][0]", "print(len(v[0]))", "print(r)"] ["1", "1"]
#guard prints ["ref r = v[0][0]", "var y = v[0][0]", "print(r, y)"] ["1 1"]
#guard prints ["ref r = v[0][0]", "v[0][0] = 5", "print(r)"] ["5"]
#guard prints ["ref r = v[0][0]", "r = v[0][0] + 1", "print(r)"] ["2"]
#guard prints ["ref r = v[0][0]", "if v[0][0] == 1:", "    print(r)"] ["1"]
#guard prints ["ref r = v[0][0]", "if True:", "    print(v[0])", "print(r)"] ["[1]", "1"]
-- A store through a reference after an earlier statement subscripts the
-- array.
#guard prints ["ref r = v[0][0]", "print(v[0])", "r = 5", "print(v[0])"] ["[1]", "[5]"]
-- An assignment locates its target before it checks the value, and a
-- subscript of an array in the target leaves the reference that the value
-- reads valid.
#guard prints ["ref r = v[0][0]", "v[0][0] = r"] []
#guard prints ["ref r = v[0][0]", "v[0][0] = r + 1"] []
#guard prints ["ref r = v2[0][0]", "v2[1][0] = r"] []
#guard prints ["ref r = v[0][0]", "v[0] = [r]"] []
#guard prints ["ref r = u[0][0][0]", "u[0][0][0] = r"] []
#guard prints ["ref r = t.a[0][0]", "t.a[0][0] = r"] []
#guard prints ["v2[1][0] = v2[0][0]", "print(v2[1])"] ["[1]"]
#guard prints ["ref r = w[0]", "w[0] = r", "print(w)"] ["[1, 2]"]
#guard prints ["ref r = aa[0][0]", "aa[0][0] = r", "print(aa[0])"] ["[1]"]
-- An error of the target's index comes first, since Mojo types the place
-- before the value.
#guard match runBody ["ref r = v[0][0]", "v[nope][0] = r"] with
  | some (.rejected ⟨"main", .unknownVariable _⟩) => true
  | _ => false
-- A value's own type error is reported.
#guard match runBody ["ref r = v[0][0]", "v[0][0] = r and True"] with
  | some (.rejected ⟨"main", .typeMismatch _ _⟩) => true
  | _ => false
-- The elements of a literal are read once its operation's operands are,
-- after the later subscripts of the array.
#guard prints ["print([v[0][0]], v[0])"] ["[1] [1]"]
#guard prints ["pair([v[0][0]], v[0])"] ["[1] [1]"]
#guard prints ["var q = [v[0][0], v[0][0]]"] []
#guard prints ["print([v[0][0]] == [v[0][0]])"] ["True"]
-- A later operand that changes a list invalidates them.
#guard stale ["print([w[0]], w.pop())"]
#guard stale ["print([x, w[0]], w.pop())"]
#guard stale ["print([w[0]] == [w.pop()])"]
-- A later operand that transfers a place gives it up only once the literal
-- is built; a call that takes it runs before.
#guard prints ["var b: List[Int] = [1]", "print([b[0]], b^)"] ["[1] [1]"]
#guard prints ["var b: List[Int] = [1]", "pairOwned([b[0]], b^)"] ["[1] [1]"]
#guard match runBody ["var b: List[Int] = [1]", "print([b[0]], takeList(b^))"] with
  | some (.rejected ⟨"main", .uninitializedUse _⟩) => true
  | _ => false
-- A literal inside a literal operand is built in its turn, before its later
-- siblings: `b^` moves `b` after `[b[0]]` reads it.
#guard prints ["var b = [1]", "var r: Array[Array[Int, 1], 2] = [[1], [0]]", "print(r > [[b[0]], b^])"]
  ["False"]
-- Its places are read after the operation's later operands, which may
-- invalidate them (#308), but a subscript of an array does not (#1395).
#guard prints ["print([[v[0][0]]], v[0])"] ["[[1]] [1]"]
#guard prints ["print([[v[0][0]]], v[0][0])"] ["[[1]] 1"]
#guard prints ["print([[v[0][0]]], len(v[0]))"] ["[[1]] 1"]
#guard stale ["print([[w[0]]], w.pop())"]
-- ... at any depth.
#guard prints ["print([[[v[0][0]]]], v[0])"] ["[[[1]]] [1]"]
#guard stale ["print([[[w[0]]]], w.pop())"]
-- ... but not after a sibling place.
#guard prints ["var q: List[List[Int]] = [v[0].copy(), [v[0][0]]]", "print(q)"] ["[[1], [1]]"]
-- A transfer among a literal's own elements moves once the literal is
-- built, before or after the nested literal (#308).
#guard prints ["var b: List[Int] = [1]", "var q: List[List[Int]] = [[b[0]], b^]", "print(q)"]
  ["[[1], [1]]"]
#guard prints ["var c: List[Int] = [2]", "var q: List[List[Int]] = [c^, [c[0]]]", "print(q)"]
  ["[[2], [2]]"]
-- A literal that initializes a value builds the nested literal in its
-- turn, before a later call takes the transfer (#1397); passed to a
-- function, it reads its place once built, after the call.
#guard runWith ["def takeCopy(var b: List[Int]) -> List[Int]:", "    return b.copy()", ""]
    ["var b: List[Int] = [1]", "var q: List[List[Int]] = [[b[0]], takeCopy(b^)]", "print(q)"] ==
  some (.finished ["[[1], [1]]"])
#guard match runWith ["def takeCopy(var b: List[Int]) -> List[Int]:", "    return b.copy()",
      "def show(q: List[List[Int]]):", "    print(q)", ""]
    ["var b: List[Int] = [1]", "show([[b[0]], takeCopy(b^)])"] with
  | some (.rejected ⟨"main", .uninitializedUse _⟩) => true
  | _ => false
-- So does a later operand's call that takes the literal's own transfer.
#guard match runWith ["def show(q: List[List[Int]], n: Int):", "    print(q, n)", ""]
    ["var b: List[Int] = [1]", "show([[b[0]], b^], takeList(b^))"] with
  | some (.rejected ⟨"main", .uninitializedUse _⟩) => true
  | _ => false
/-- A function `f` that takes such an array by the convention `conv`, and
prints an element of a list in it beside the list. -/
private def fn (f conv : String) : List String :=
  [s!"def {f}({conv}v: Array[List[Int], 1]):", "    print(v[0][0], v[0])", ""]

/-- A struct `S` with a method `m` that takes `self` by the convention
`conv`, and prints such an element beside its list. -/
private def method (conv : String) : List String :=
  ["@fieldwise_init", "struct S(Movable):", "    var a: Array[List[Int], 1]",
   s!"    def m({conv}self):", "        print(self.a[0][0], self.a[0])", ""]

-- An array held `mut`, `ref` or `var`, as a parameter or as `self`, is
-- subscripted as any other (#1395).
#guard runWith (fn "mt" "mut ") ["mt(v)"] == some (.finished ["1 [1]"])
#guard runWith (fn "rf" "ref ") ["rf(v)"] == some (.finished ["1 [1]"])
#guard runWith (fn "own" "var ") ["own(v^)"] == some (.finished ["1 [1]"])
#guard runWith ["def rfAlias(ref v: Array[List[Int], 1]):", "    ref e = v",
  "    print(e[0][0], e[0])", ""] ["rfAlias(v)"] == some (.finished ["1 [1]"])
#guard runWith ["struct T2(Movable):", "    var a: Array[List[Int], 1]",
  "    def __init__(out self):", "        self.a = [[1]]", "        print(self.a[0][0], self.a[0])", ""]
  ["var t2 = T2()", "print(t2.a[0])"] == some (.finished ["1 [1]", "[1]"])
-- A reference that a call returns, through a `mut` or a `read` parameter.
#guard prints ["ref e = firstMut(v)", "print(e[0][0], e[0])"] ["1 [1]"]
#guard prints ["ref e = firstRead(v)", "print(e[0][0], e[0])"] ["1 [1]"]
-- A `ref` binding to a place reached through `p^`.
#guard prints ["ref e = t^.a", "print(e[0][0], e[0])"] ["1 [1]"]
-- On a later iteration of a loop, and only while the reference is in scope.
#guard prints ["ref r = v[0][0]", "var i = 0", "while i < 2:", "    print(r)", "    print(v[0])",
  "    i += 1"] ["1", "[1]", "1", "[1]"]
#guard prints ["if True:", "    ref r = v[0][0]", "    print(v[0])", "ref r = v[0][0]", "print(r)"]
  ["[1]", "1"]
#guard runWith (method "mut ") ["var s = S([[1]])", "s.m()"] == some (.finished ["1 [1]"])
#guard runWith (method "ref ") ["var s = S([[1]])", "s.m()"] == some (.finished ["1 [1]"])
-- A `read` parameter or `self`.
#guard runBody ["rd(v)", "rdAlias(v)", "t.rs()"] == some (.finished ["1 [1]", "1 [1]", "1 [1]"])

-- None of these subscripts invalidates a reference that is still to be read.
#guard prints ["print(v[0][0], v)"] ["1 [[1]]"]
#guard prints ["print(v[0][0], len(v))"] ["1 1"]
#guard prints ["print(z[0][0][0], z[0])"] ["1 [[1]]"]
#guard prints ["print(v[0], v[0][0])"] ["[1] 1"]
#guard prints ["print(len(v[0]), v[0][0])"] ["1 1"]
#guard prints ["print(v[0][0] + x, v[0])"] ["2 [1]"]
#guard prints ["print(v[0][v[0][0] - 1])"] ["1"]
#guard prints ["v[0][0] = v[0][0] + 1", "print(v[0])"] ["[2]"]
#guard prints ["ref e = v[0]", "print(e[0], e)"] ["1 [1]"]
#guard prints ["ref r = v[0]", "print(v[0])", "print(r)"] ["[1]", "[1]"]
#guard prints ["ref r = v[0][0]", "print(v)", "print(r)"] ["[[1]]", "1"]
#guard prints ["print(t^.a[0][0], t^.a[0])"] ["1 [1]"]
#guard prints ["print(t.a[0][0], t^.a[0])"] ["1 [1]"]
#guard prints ["print([aa[0][0]] == aa[0])"] ["True"]
#guard prints ["print(v[0] == [v[0][0]])"] ["True"]
#guard prints ["print([v[0][0] + 0], v[0])"] ["[1] [1]"]
#guard prints ["print(len([v[0][0]]), v[0])"] ["1 [1]"]
#guard prints ["print([v[0][0]] == [1], v[0])"] ["True [1]"]
#guard prints ["var q = [v[0][0]]", "print(q, v[0])"] ["[1] [1]"]
-- A store through a reference whose value subscripts the array.
#guard prints ["ref r = v[0][0]", "r = v[0][0] + 1", "print(v[0])"] ["[2]"]

-- A comparison with a literal that part 2 of #166 converts: the subscript
-- on the right leaves the element that the literal reads late valid.
#guard prints ["print([v[0][0]] == v[0])"] ["True"]
#guard prints ["print([v[0][0]] == v[0].copy())"] ["True"]

end MojoGrimoireTest.Parse.ArraySubscripts
