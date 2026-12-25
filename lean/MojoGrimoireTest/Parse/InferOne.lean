import MojoGrimoire.Comptime.Evaluate

/-!
Tests of the inference of one function among declarations made ready
(`MojoGrimoire.Parse.Ready`): it gives what inference of the whole program
gives, also when the same declarations serve one function after another.
-/

namespace MojoGrimoireTest.Parse.InferOne

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Comptime

/-- Whether each function of the program `ls`, put after its declarations
with the name `askedVariable`, is inferred the same way among the declarations
made ready once, as `Ready.infer` hands them on, as in the whole program. -/
private def agrees (ls : List String) : Bool := Id.run do
  let .ok raw := parseRaw ("\n".intercalate ls) | return false
  let decls := bodiless raw
  let mut r := ready decls
  for fd in raw.funs do
    unless (raw.generics.lookup fd.name).isSome do
      let fd := { fd with name := MojoGrimoire.Parse.askedVariable }
      let whole := inferRaw { decls with funs := decls.funs ++ [fd] }
      let (one, r') := r.infer fd
      unless whole.funs.find? (·.name == MojoGrimoire.Parse.askedVariable) == some one do return false
      r := r'
  return true

/-- As `agrees`, among declarations that are made ready one after another: each
struct first has no methods, then each of them in turn, and the functions
follow. A default value is `0` until its function is there, and then moves
before those that wait (`withLaterDefaults`). Also whether it never had to start again, unless `restarts`. -/
private def growing (ls : List String) (restarts : Bool := false) : Bool := Id.run do
  let .ok raw := parseRaw ("\n".intercalate ls) | return false
  let whole := bodiless raw
  let mut now := { whole with structs := [], funs := [] }
  let mut r := ready now
  let mut steps : List Program := []
  for (sd, i) in whole.structs.zipIdx do
    for k in List.range (sd.methods.length + 1) do
      steps := steps ++ [{ whole with
        structs := whole.structs.take i ++ [{ sd with methods := sd.methods.take k }], funs := [] }]
  for k in List.range (whole.funs.length + 1) do
    steps := steps ++ [{ whole with funs := whole.funs.take k }]
  for step in steps do
    let (known, later) := whole.defaults.partition fun (key, _) => step.funs.any (·.name == key)
    now := { step with defaults := known ++ later.map fun (key, ds) => (key, ds.map fun (x, _) => (x, .int 0)) }
    let some r' := if restarts || (r.grown now).isSome then some (r.follow now) else none | return false
    r := r'
    for fd in raw.funs do
      let fd := { fd with name := askedVariable }
      let one := (r.infer fd).1
      let whole := inferRaw { now with funs := now.funs ++ [fd] }
      unless whole.funs.find? (·.name == askedVariable) == some one do return false
      -- The types that one function needs stay for the next.
      r := (r.infer fd).2
  return true

private def structs : List String := [
  "trait Named:", "    def name(self) -> String: ...",
  "    def twice(self) -> String:", "        return self.name() + self.name()",
  "@fieldwise_init", "struct P(Copyable, Equatable, Named):", "    var a: Int", "    var b: List[Int]",
  "    def name(self) -> String:", "        return \"P\"",
  "    def at(self, i: Int) -> Int:", "        return self.b[i]",
  "    def at(self, s: String) -> String:", "        return s"]

#guard agrees (structs ++ [
  "def f(p: P) -> Int:", "    var x = p.at(0)", "    var y = p.at(\"a\")", "    return x",
  "def g(p: P) -> Bool:", "    var t = (p.a, p.twice())", "    var u = t[1]", "    return p != p",
  "def h() -> Int:", "    var t = (1, True)", "    var x = 1", "    if t[1]:", "        var x = \"s\"",
  "    var o = Optional(x)", "    return o.value()",
  "def main():", "    var xs = [f(P(1, [2])), 3]", "    for x in xs:", "        print(x)"])

#guard growing (structs ++ [
  "def f(p: P) -> Int:", "    var x = p.at(0)", "    return x",
  "def g(p: P) -> Bool:", "    var t = (p.a, p.a)", "    var u = t[1]", "    return p == p",
  "def f(p: P, x: Int) -> Int:", "    return f(p) + x",
  "def h() -> Int:", "    var t = (1, True)", "    var o = Optional(P(1, [2]))", "    return f(o.value(), 2)",
  "def main():", "    var xs = [f(P(1, [2])), 3]", "    for x in xs:", "        print(x)"])

-- The types of the library that a signature names stay, and so do the default
-- values that were there, though others come before them.
#guard growing [
  "@fieldwise_init", "struct Q(Copyable):", "    var d: Dict[Int, String]", "    var n: Int",
  "    def at(self, k: Int = 1) raises -> String:", "        return self.d[k]",
  "def last(x: Int, y: Int = 7) -> Int:", "    return x + y",
  "def f(q: Q, k: Int = 2) raises -> String:", "    var s = q.d[k]", "    return s + q.at(k)",
  "def g(d: Dict[String, Q]) raises -> Int:", "    var n = d[\"a\"].n", "    return last(n)",
  "def first(s: String = \"b\") -> String:", "    var t = s + \"c\"", "    return t^",
  "def main() raises:", "    var q = Q({2: \"x\"}, 3)", "    print(f(q), first(), last(1))"]

-- A type in a signature may be that of an expression, which names other
-- declarations.
private def typesOfExpressions : List String := structs ++ [
  "def make(n: Int) -> P:", "    return P(n, [n])",
  "def f(p: P, x: type_of(p.a)) -> Int:", "    var y = x", "    return y",
  "def g(x: type_of(make(1))) -> type_of(x.b):", "    var y = x.b.copy()", "    return y^",
  "def h(x: type_of(make(1).at(\"a\"))) -> Int:", "    var y = x", "    return len(g(make(2)))",
  "def main():", "    var n = f(make(3), 4)", "    print(n)"]

#guard agrees typesOfExpressions
#guard growing (restarts := true) typesOfExpressions

-- A call of a generic function declares its instance, and a type that hides
-- `List` keeps its own fields.
#guard agrees (structs ++ [
  "def same[T: Copyable & Deinitable](x: T) -> T:", "    return x.copy()",
  "def two[T: Copyable & Deinitable](x: T) -> T:", "    return same(x)",
  "def f(p: P) -> Int:", "    var q = same(p)", "    var n = two(q.a)", "    return n",
  "def g() -> String:", "    var s = two(\"a\")", "    return s",
  "def main():", "    var t = same((1, 2))", "    print(t[0])"])

#guard agrees [
  "@fieldwise_init", "struct List(Copyable):", "    var size: Int",
  "def f() -> Int:", "    var b = List(3)", "    var n = b.size", "    return n",
  "def main():", "    print(f())"]

-- The origins in the signature of a function are found among the declarations.
#guard agrees [
  "@fieldwise_init", "struct P(Copyable):", "    var a: Int", "    var b: List[Int]",
  "def f(ref p: P) -> Pointer[Int, origin_of(p.a)]:", "    return Pointer(to=p.a)",
  "def g(q: Pointer[Int, _], p: P) -> Int:", "    var r = Pointer(to=p.b[0])", "    return q[] + r[]",
  "def h(mut p: P):", "    f(p)[] = 3", "    var n = g(f(p), p)", "    print(n)",
  "def main():", "    var p = P(1, [2])", "    h(p)", "    print(p.a)"]

-- The calls in a function say which copies of one with `*xs` it needs.
#guard agrees [
  "def count(*xs: Int) -> Int:", "    return len(xs)",
  "def f() -> Int:", "    var n = count(1, 2, 3)", "    return n",
  "def g(a: Int) -> Int:", "    return count() + count(a, a)",
  "def main():", "    print(f(), g(1))"]

-- What a call that never returns uses is written out in each function.
#guard agrees [
  "from std.sys import exit",
  "def fail(code: Int) -> Never:", "    exit(code)",
  "def f(var xs: List[Int]) -> Int:", "    if len(xs) == 0:", "        fail(2)", "    return xs[0]",
  "def main():", "    print(f([1]))", "    exit(0)"]

end MojoGrimoireTest.Parse.InferOne
