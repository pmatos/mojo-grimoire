import MojoGrimoire.Driver.Main

/-!
Tests of `type_of(e)` and of `reflect[T]` (#1946). The rules are checked by the
probes of `tests/sweep/type-of/` and `tests/sweep/reflection/` and by random
programs; this is one test of each part of them. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Comptime.TypeOf

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error e.message
  | .error (.outside o) => .error o.message
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | _ => .error "stopped"

/-- A struct with two fields and a function that prints, before a program. -/
private def names : String := "@fieldwise_init
struct P(Movable, Writable):
    var x: Int
    var y: Bool
def say(n: Int) -> Int:
    print(\"say\", n)
    return n
"

private def prints (source : String) (out : List String) : Bool := (result (names ++ source)).toOption == some out

private def fails (source error : String) : Bool :=
  match result (names ++ source) with
  | .error e => e == error
  | .ok _ => false

-- The expression is checked but does not run.
#guard prints "def main():
    var y: type_of(say(1)) = 3
    print(y)
" ["3"]
#guard fails "def main():
    var y: type_of(say(True, 1)) = 3
" "arityMismatch"

-- It is no use: a value that was moved away still has a type.
#guard prints "def main():
    var p = P(1, True)
    var q = p^
    var r: type_of(p) = q^
    print(r.x)
" ["1"]

-- A literal keeps its type, which has one value; as an argument in brackets it
-- is an ordinary type.
#guard prints "def main():
    var y: type_of(3) = 3
    print(y + 1)
" ["4"]
#guard fails "def main():
    var y: type_of(3) = 4
" "typeMismatch"
#guard prints "def main():
    var y: List[type_of(3)] = [4]
    print(y[0])
" ["4"]

-- So does a function.
#guard fails "def tell(n: Int) -> Int: return n
def main():
    var y: type_of(say) = tell
" "typeMismatch"

-- The type of a type has no value of a program.
#guard fails "def main():
    var y: type_of(Int) = 3
" "typeMismatch"

-- What a claim tells of the type of an argument.
#guard prints "def f(x: Some[AnyType]) where conforms_to(type_of(x), Writable): print(x)
def main(): f(3)
" ["3"]

-- Names, and the fields of a struct.
#guard prints "def main():
    comptime R = reflect[P]
    print(R.name(), R.base_name(), R.field_count())
    comptime for i in range(R.field_count()):
        comptime n = R.field_names()[i]
        print(n, reflect[R.field_types()[i]].name())
    print(R.field_index[\"y\"](), reflect[R.Field[\"y\"].T].name(), R.field_offset[name=\"y\"]())
" ["main.P P 2", "x SIMD[DType.int, 1]", "y Bool", "1 Bool 8"]

-- A reference to a field reads and changes it.
#guard prints "def main():
    var p = P(1, True)
    reflect[P].field_ref[0](p) = 7
    print(p.x, reflect[P].field_ref[1](p))
" ["7 True"]

-- An index that no field has is an error only where the code is reached.
#guard fails "def main(): print(reflect[reflect[P].field_types()[2]].name())\n" "failedEvaluation"
#guard fails "def main(): print(reflect[P].fields())\n" "unknownAttribute"

-- The number of fields is known in an instance, and so chooses a branch.
#guard prints "def f[T: AnyType]():
    comptime if reflect[T].field_count() == 2: print(\"two\")
    else: print(\"other\")
def main():
    f[P]()
    f[Int]()
" ["two", "other"]

-- What the types of the library that hold values conform to follows from them.
#guard prints "def main():
    print(comptime (conforms_to(Optional[String], ImplicitlyCopyable)),
        comptime (conforms_to(Tuple[Int, List[Int]], ImplicitlyCopyable)),
        comptime (conforms_to(Tuple[Int, List[Int]], KeyElement)),
        comptime (conforms_to(Array[P, 2], Writable)),
        comptime (conforms_to(Array[P, 2], Defaultable)))
" ["True False True True False"]

-- Of two generic functions that fit, the one whose parameters cost less is called.
#guard prints "def f[T: ImplicitlyCopyable & Deinitable, n: Int = 1](a: T, var b: String) -> Int: return 1
def f[n: Int = 1, m: Int = 1](ref a: String, b: String) -> Int: return 2
def main():
    var s = String(\"q\")
    print(f(s, s))
" ["2"]

-- A parameter of the type of a literal stands for the literal of the call.
#guard prints "def f(a: IntLiteral) -> Int:
    var x: Int8 = a
    return Int(x) + a
def g(a: IntLiteral) -> Int: return 1
def g(a: Int) -> Int: return 2
def h(a: StringLiteral = \"ab\") -> String: return a + \"c\"
def main():
    var n = 3
    print(f(300), g(3), g(n), h(), h(\"x\"))
" ["344 1 2 abc xc"]
#guard fails "def f(a: IntLiteral): print(a)\ndef main():\n    var n = 3\n    f(n)\n" "typeMismatch"
#guard fails "def f(a: IntLiteral):\n    comptime k = a\n    print(k)\ndef main():\n    f(3)\n" "valueAsType"

-- What `reflect_fn` says of a function, one that a parameter holds too.
#guard prints "from std.reflection import get_function_name, get_linkage_name
struct S:
    @staticmethod
    def m(var a: String, *, b: Bool): pass
def e(n: Int) -> Int: return n
def f[g: def(Int) thin -> Int](): print(get_function_name[g]())
def main():
    f[e]()
    print(get_function_name[S.m](), get_linkage_name[S.m]())
" ["e", "m main::S::m(::String$,b:::Bool)"]

-- The place of the call that runs an inlined function.
#guard prints "from std.reflection import call_location
@inline(.always)
def g() -> Int:
    var p = call_location()
    return p.line() * 100 + p.column()
def main():
    print(g())
" ["1412"]

-- A member of a library type with its arguments, and the pointer of a list (#1224).
#guard prints "def f(x: List[Int].T) -> List[String].T: return String(x)
def main():
    var a: Array[Optional[Int].T, Array[Int, 2].length] = [1, 2]
    print(a, f(3), List[Int].T(4) + 1, List[Int].__unsafe_is_trivially_movable)
" ["[1, 2] 3 5 True"]
#guard prints "def main():
    var xs: List[Int] = [1, 2]
    _ = xs._InteriorOrigin
    _ = xs._PointerType
    print(List[Int]._PointerType == Pointer[Int, MutUntrackedOrigin])
" ["True"]
#guard fails "def main():\n    var xs: List[Int] = [1]\n    var p: List[Int]._PointerType = xs.unsafe_ptr()\n" "typeMismatch"
#guard fails "def main():\n    _ = List[Int].Foo\n" "unknownAttribute"

-- A signature that waits for the type of an expression is read for a call without its name (#2506).
#guard prints "@fieldwise_init
struct Adder(Copyable):
    var by: Int
    def __call__(self, n: Int) -> type_of(n):
        return n + self.by
comptime N = Adder(2)(3)
def f(xs: Array[Int, N]) -> Int:
    return len(xs)
def main():
    print(f(Array[Int, N](fill=1)))
" ["5"]
#guard prints "@fieldwise_init
struct V(Copyable, Comparable):
    var by: Int
    def __lt__(self, o: Self) -> type_of(self.by < o.by):
        return self.by < o.by
    def __eq__(self, o: Self) -> Bool:
        return self.by == o.by
def main():
    print(V(2) < V(4), max(V(1), V(3)).by)
" ["True 3"]
#guard fails "@fieldwise_init
struct V(Copyable, Comparable):
    var by: Int
    def __lt__(self, o: Self) -> type_of(self < o):
        return self.by < o.by
    def __eq__(self, o: Self) -> Bool:
        return self.by == o.by
def main():
    print(V(2) < V(4))
" "recursiveStruct"

-- One that the signature of a later method of the struct needs stays read.
#guard prints "@fieldwise_init
struct V[n: Int](Copyable, Sized):
    var x: Int
    def __len__(self) -> type_of(self.x):
        return self.x
    def to[k: Int](self) -> V[k]:
        return V[k](self.x)
def main():
    print(len(V[1](3).to[2]()))
" ["3"]

end MojoGrimoireTest.Comptime.TypeOf
