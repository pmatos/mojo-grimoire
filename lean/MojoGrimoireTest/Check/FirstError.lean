import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of which error of a program is the first (#1597): what a use needs of
the declaration it names, and the rounds in which the other declarations have
their turns. The programs are among the probes of `tests/sweep/names-order/`,
where the compiler's results are recorded.
-/

namespace MojoGrimoireTest.Check.FirstError

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The rejection of the program whose lines are `ls`, or `none` when the
parser or the checker accepts it. -/
private def rejection (ls : List String) : Option (Name × CheckError) :=
  match parse ("\n".intercalate (ls ++ ["def main():", "    pass", ""])) with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some (r.decl, r.error)

/-- The rejection of the function `f(params)` whose body is `line` and then an
error of its own, beside the struct `S` that names `traits` and has a field of
an unknown type, and the declarations `more`. -/
private def usesS (params line : String) (traits : String := "") (more : List String := []) :
    Option Name :=
  (rejection ([s!"def f({params}):", "    " ++ line, "    var q: Bool = zz", s!"struct S{traits}:",
    "    var x: Int", "    var y: Nope", "    def m(self) -> Int:", "        return 1"] ++ more)).bind
    fun (_, e) => match e with | .unknownVariable x => some x | _ => none

-- The name of a struct needs only its traits.
#guard usesS "s: S" "pass" == some "zz"
#guard usesS "s: S" "pass" "(Nope2)" == some "Nope2"
#guard usesS "" "var s: S" == some "zz"
#guard usesS "" "var s: List[S]" == some "zz"
#guard usesS "s: S" "_ = s" == some "zz"
#guard usesS "s: S" "ref r = s" == some "zz"
-- A value that is made, copied, moved or converted to needs what it holds.
#guard usesS "" "var s = S(1)" == some "Nope"
#guard usesS "s: S" "var t = s" "(ImplicitlyCopyable)" == some "Nope"
#guard usesS "var s: S" "var t = s^" == some "Nope"
#guard usesS "" "var s: S = 1" == some "Nope"
#guard usesS "s: S" "s" == some "Nope"
-- So does a member, an operator, a condition, and a list as a parameter.
#guard usesS "s: S" "_ = s.x" == some "Nope"
#guard usesS "s: S" "_ = s.m()" == some "Nope"
#guard usesS "s: S" "_ = s + 1" == some "Nope"
#guard usesS "s: S" "_ = s[0]" == some "Nope"
#guard usesS "xs: List[S]" "pass" == some "Nope"
#guard usesS "mut xs: List[S]" "pass" == some "zz"
#guard usesS "var xs: List[S]" "pass" == some "zz"
#guard usesS "mut xs: List[S]" "_ = len(xs)" == some "Nope"
-- An argument that is only read or moved needs nothing, a copy does.
private def takesS : List String := ["def g(var a: S):", "    pass", "def h() -> S:", "    while True: pass"]
#guard usesS "var s: S" "g(s^)" "" takesS == some "zz"
#guard usesS "s: S" "g(s)" "(ImplicitlyCopyable)" takesS == some "Nope"
#guard usesS "" "var t = h()" "" takesS == some "zz"
#guard usesS "" "h()" "" takesS == some "Nope"

-- A call needs the signatures of all overloads, and comes before its arguments.
#guard rejection ["def f():", "    g(zz)", "def g(a: Int):", "    pass", "def g(a: Nope):", "    pass"] ==
  some ("g", .unknownVariable "Nope")
#guard rejection ["def f():", "    g(zz)", "def g(a: Int):", "    pass", "def g(a: Int):", "    pass"] ==
  some ("", .duplicate "g")
#guard usesS "" "g(1, 2)" "" ["def g(xs: List[S]):", "    pass"] == some "Nope"
-- A call that fits nothing comes before what follows it.
#guard rejection ["def f():", "    _ = h(1, 2) + g(1)", "def h(a: Int) -> Int:", "    return a",
    "def g(a: Nope) -> Int:", "    return 1"] == some ("f", .arityMismatch "h" 1 2)
-- The receiver of a subscript comes before its method, and the getter before the setter.
private def subscripts : List String := ["struct S:", "    def __getitem__(self, i: Nope) -> Int:", "        return 1",
  "    def __setitem__(self, i: Int, v: Nope2):", "        pass"]
#guard rejection (["def f(xs: List[S]):", "    _ = xs[zz][0]"] ++ subscripts) ==
  some ("f", .unknownVariable "zz")
#guard rejection (["def f(s: S):", "    s[zz] = 1"] ++ subscripts) ==
  some ("S.__getitem__", .unknownVariable "Nope")
-- A repeated name in a function type comes before what follows it there.
#guard rejection ["def f(g: def(a: Int, a: Int, b: Y) thin -> None):", "    pass", "struct Y(Nope):", "    pass"] ==
  some ("f", .duplicate "a")
-- A call tries each overload, even after one that fits.
#guard rejection ["def f():", "    g(3)", "    _ = zz", "def g(a: Int):", "    pass", "def g(a: S):", "    pass",
    "struct S:", "    var x: Nope"] == some ("S", .unknownVariable "Nope")
-- It gives an overload up at the first argument that does not fit.
#guard (rejection ["def f():", "    g(3, 4)", "def g(a: Bool, b: S):", "    pass", "def g():", "    pass",
    "struct S:", "    var x: Nope"]).map (·.1) == some "f"
-- Nothing but a list becomes a list, whatever its elements are.
#guard (rejection ["def f():", "    var t: List[S] = 3", "struct S:", "    var x: Nope"]).map (·.1) == some "f"
#guard rejection ["def f():", "    var t: List[List[S]] = 3", "struct S:", "    var x: Nope"] ==
  some ("S", .unknownVariable "Nope")
-- A type of the library in brackets needs what the struct in it holds.
#guard rejection ["def f():", "    g[List[S]]()", "    zz()", "def g[T: AnyType]():", "    pass",
    "struct S(Copyable):", "    var x: Nope"] == some ("S", .unknownVariable "Nope")
#guard rejection ["def f():", "    g[S]()", "    zz()", "def g[T: AnyType]():", "    pass",
    "struct S(Copyable):", "    var x: Nope"] == some ("f", .unknownVariable "zz")
-- Never a body, whose turn comes later.
#guard rejection ["def f():", "    g(zz)", "def g(a: Int):", "    nope()"] ==
  some ("f", .unknownVariable "zz")
-- A signature that needs itself.
#guard rejection ["def f(a: f):", "    pass"] == some ("f", .recursiveStruct "f")

-- The bodies of functions come before the members of structs.
#guard rejection ["struct S:", "    var x: Int", "    def m(self):", "        zz()", "def f():", "    yy()"] ==
  some ("f", .unknownVariable "yy")
-- All methods of one name come at the first of them.
#guard rejection ["struct S:", "    def m(self):", "        pass", "    def n(self):", "        yy()",
    "    def m(self, a: Int):", "        zz()"] == some ("S.m$1", .unknownVariable "zz")
-- What a trait requires is needed after the members, and asked for last.
private def lacking : List String := ["struct S(Q):", "    var x: Int", "trait Q:", "    def q(self): ..."]
#guard rejection lacking == some ("S", .traitConformance "S" "Q")
#guard rejection (lacking ++ ["struct R:", "    def m(self):", "        zz()"]) ==
  some ("R.m", .unknownVariable "zz")

end MojoGrimoireTest.Check.FirstError
