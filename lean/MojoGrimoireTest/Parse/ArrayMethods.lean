import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the methods of `Array` (#912): `__len__`, `__getitem__`,
`__contains__`, `unsafe_get` and `concat`, and the members outside the
subset. Each verdict and output is the pinned compiler's for the program,
but for `unsafe_get` out of range, which fails as the compiler's checked
build does (#910), and the exit 3 of a member outside the subset (#911).
-/

namespace MojoGrimoireTest.Parse.ArrayMethods

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- `main`, on line 1, whose body is `body`, from line 2. -/
private def inMain (body : List String) : List String := "def main():" :: body.map ("    " ++ ·)

private def prints (body : List String) (out : List String) : Bool :=
  runLines (inMain body) == some (.finished out)

/-- Whether `main`, whose body is `body`, is rejected with an error that
`kind` accepts. -/
private def rejects (body : List String) (kind : CheckError → Bool) : Bool :=
  match runLines (inMain body) with
  | some (.rejected ⟨"main", e⟩) => kind e
  | _ => false

/-- Whether `main`, whose body is `body`, is outside the subset as the
member `m` of an array, at the line `n`. -/
private def outsideAt (body : List String) (n : Nat) (m : Name) : Bool :=
  match readLines (inMain body) with
  | .error (.outside o) => o == ⟨n, s!"the member `{m}` of an array"⟩
  | _ => false

private def ints : String := "var a = [1, 2, 3]"

-- `__len__` gives the size; `__getitem__` and `unsafe_get` the element.
#guard prints [ints, "var b = [[True], [False]]", "print(a.__len__(), b.__len__(), b[0].__len__())"]
  ["3 2 1"]
#guard prints [ints, "var i = 2", "print(a.__getitem__(0), a.__getitem__(i), a.unsafe_get(i - 1))"]
  ["1 3 2"]
#guard prints [ints, "print(a.__getitem__([1]), a^.__getitem__(2), a^.__len__())"] ["2 3 3"]

-- They are references: bound, changed through and passed `mut`.
#guard prints [ints, "ref r = a.__getitem__(1)", "r = 9", "ref s = a.unsafe_get(2)", "s = 8",
  "print(a[1], a[2])"] ["9 8"]
#guard runLines ["def f(a: Array[Int, 3]):", "    ref r = a.__getitem__(1)", "    r = 9",
  "def main():", "    var a = [1, 2, 3]", "    f(a)"] |>.any
  (· matches .rejected ⟨"f", .immutablePlace _⟩)

-- The call by name checks a constant index only at run time.
#guard runLines (inMain [ints, "print(a.__getitem__(2))", "print(a.__getitem__(3))"]) ==
  some (.failed .indexOutOfBounds ["3"])
#guard runLines (inMain [ints, "print(a.__getitem__(-1))"]) == some (.failed .indexOutOfBounds [])
#guard runLines (inMain [ints, "print(a.unsafe_get(3))"]) == some (.failed .indexOutOfBounds [])
#guard rejects [ints, "print(a[3])"] (· matches .constantIndexOutOfBounds _)

-- The index of `unsafe_get` is passed by reference, beside the array that
-- `unsafe_get` takes `ref`, which promises read-only access: it may be a
-- location in the array (#1395), and so may an index in another array or
-- field, or a computed one.
#guard prints [ints, "print(a.unsafe_get(a[0]))"] ["2"]
#guard prints [ints, "print(a.unsafe_get(a.unsafe_get(0)))"] ["2"]
#guard prints [ints, "ref i = a[0]", "print(a.unsafe_get(i))"] ["2"]
#guard prints ["var n = [[1, 0], [0, 1]]", "print(n[0].unsafe_get(n[1][0]))"] ["1"]
#guard prints [ints, "var b = [1, 0]", "print(a.unsafe_get(b[0]), a.unsafe_get(a[0] + 0), a.__getitem__(a[0]))"]
  ["2 2 2"]
#guard prints ["var a = [1, 2, 0]", "ref r = a[0]", "print(a^.unsafe_get(a[0]), a^.unsafe_get(a.unsafe_get(0)), a^.unsafe_get(r))"]
  ["2 2 2"]
#guard runLines ["def f(a: Array[Int, 3]):", "    print(a.unsafe_get(a[0]), a.unsafe_get(a.unsafe_get(0)))",
  "def main():", "    f([1, 2, 0])"] == some (.finished ["2 2"])

-- `__contains__` compares elements, and borrows a transfer.
#guard prints [ints, "print(a.__contains__(2), a.__contains__(4), a.__contains__([3]))"]
  ["True False True"]
#guard prints ["var a = [[1], [2]]", "var b = [2]", "print(a.__contains__(b^), b[0])"] ["True 2"]

-- `concat` consumes both arrays.
#guard prints [ints, "var b = [4]", "var c = a^.concat(b^)", "print(len(c), c[3])"] ["4 4"]
#guard prints [ints, "var c: Array[Int, 3] = a^.concat([])", "print(len(c))"] ["3"]
#guard rejects [ints, "var b = [4]", "var c = a.concat(b^)"] (· matches .implicitCopy _)
#guard rejects [ints, "var c = a^.concat([True])"] (· matches .typeMismatch ..)
#guard rejects [ints, "var c = a^.concat(1)"] (· matches .typeMismatch ..)
#guard rejects [ints, "var c: Array[Int, 5] = a^.concat([4])"] (· matches .typeMismatch ..)
#guard rejects [ints, "var c = a^.concat([4])", "print(a[0])"] (· matches .uninitializedUse _)

-- Misfits: a getter's are `noMatchingMethod`, the others' one signature's.
#guard rejects [ints, "print(a.__getitem__(1, 2))"] (· matches .noMatchingMethod _)
#guard rejects [ints, "print(a.__getitem__(True))"] (· matches .noMatchingMethod _)
#guard rejects [ints, "print(a.__len__(1))"] (· matches .arityMismatch ..)
#guard rejects [ints, "print(a.unsafe_get(True))"] (· matches .typeMismatch ..)
#guard rejects [ints, "print(a.unsafe_get([1]))"] (· matches .typeMismatch ..)
#guard rejects [ints, "print(a.__contains__(True))"] (· matches .typeMismatch ..)
#guard rejects [ints, "print(a.__bool__())"] (· matches .unknownAttribute "Array" "__bool__")
#guard rejects [ints, "a.clear()"] (· matches .unknownAttribute "Array" "clear")

-- The members whose types the model lacks are outside the subset, on an
-- array only; a struct's member of that name is checked as usual.
#guard outsideAt [ints, "print(a.__len__())", "a._to_device_type()"] 4 "_to_device_type"
#guard outsideAt [ints, "var b = [a.copy()]", "if True:", "    _ = b[0].__reversed__()"] 5 "__reversed__"
#guard outsideAt [ints, "print(a._array)"] 3 "_array"
#guard outsideAt ["var xs: List[Array[Int, 1]] = [[1]]", "print(xs[0].get_type_name())"] 3 "get_type_name"
#guard runLines ["@fieldwise_init", "struct P(Copyable):", "    var x: Int",
  "    def write_to(self) -> Int:", "        return self.x",
  "def main():", "    var p = P(4)", "    print(p.write_to())"] == some (.finished ["4"])
-- An iterator over an array is a value of its own (#1825).
#guard prints [ints, "var it = a.__iter__()", "for x in it:", "    print(x)"] ["1", "2", "3"]
-- A parameter and a field through `self` have their declared types.
#guard match readLines ["def f(a: Array[Int, 2]):", "    _ = a.__reversed__()",
    "struct H(Movable):", "    var a: Array[Int, 2]", "    def __init__(out self):",
    "        self.a = [1, 2]", "    def go(self):", "        print(self.a._to_device_type())"] with
  | .error (.outside o) => o == ⟨2, "the member `__reversed__` of an array"⟩
  | _ => false
#guard match readLines ["struct H(Movable):", "    var a: Array[Int, 2]",
    "    def __init__(out self):", "        self.a = [1, 2]", "    def go(self):",
    "        print(self.a._to_device_type())"] with
  | .error (.outside o) => o == ⟨6, "the member `_to_device_type` of an array"⟩
  | _ => false
-- The hash and the text of an array are written to a value of their own kind.
#guard rejects [ints, "print(a.__hash__())"] (· matches .arityMismatch ..)
#guard rejects [ints, "a.write_to(a)"] (· matches .typeMismatch ..)
-- The element type of `__contains__` must conform to Equatable.
#guard runLines ["def nothing():", "    pass", "def main():", "    var a = [nothing()]",
  "    print(a.__contains__(nothing()))"] |>.any
  (· matches .rejected ⟨"main", .violatedConstraint (.array .noneType 1) "__contains__"⟩)
-- A literal argument of `concat` gives its length even when inference types
-- it only against the parameter.
#guard runLines ["def main():", "    var x: List[Int] = [1]", "    var a = [x^]",
  "    var c = a^.concat([[], [2]])", "    print(len(c), len(c[1]), len(c[2]))"] ==
  some (.finished ["3 0 1"])
-- Nested calls infer each argument once.
#guard runLines ["def f(a: Array[Int, 3]):", "    print(" ++ String.join (List.replicate 40 "a.unsafe_get(") ++
  "0" ++ String.join (List.replicate 40 ")") ++ ")", "def main():", "    f([0, 0, 0])"] ==
  some (.finished ["0"])
#guard prints ((List.range 25).map (fun i => s!"var a{i} = [{i}]") ++
  ["var c = " ++ String.join ((List.range 24).map (fun i => s!"a{i}^.concat(")) ++ "a24^" ++
    String.join (List.replicate 24 ")"), "print(len(c), c[24])"]) ["25 24"]
#guard rejects ["var a = [0, 0, 0]", "print(" ++ String.join (List.replicate 30 "a.unsafe_get(") ++
  "0" ++ String.join (List.replicate 30 ", 1)") ++ ")"] (· matches .arityMismatch ..)
#guard rejects ((List.range 30).map (fun i => s!"var a{i} = [{if i % 2 == 0 then "1" else "True"}]") ++
  ["var c = " ++ String.join ((List.range 29).map (fun i => s!"a{i}^.concat(")) ++ "a29^" ++
    String.join (List.replicate 29 ")")]) (· matches .typeMismatch ..)
-- The number of elements is a compile-time member of the type (#982, #2060), and
-- one of the value (#1332).
#guard prints [ints, "print(a.length)"] ["3"]

end MojoGrimoireTest.Parse.ArrayMethods
