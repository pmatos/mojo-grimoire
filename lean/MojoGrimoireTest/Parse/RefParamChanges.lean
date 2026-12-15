import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a place passed to a `ref` parameter (#314, #1395). A `ref`
parameter promises read-only access, so passing a place to one changes
nothing: the references into the elements of a list it holds stay valid,
whatever the place, and only a `mut` parameter may change it. Each verdict
and output is the pinned compiler's for the program, probed on the nightly
1.4.0.dev2026121305.
-/

namespace MojoGrimoireTest.Parse.RefParamChanges

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations the programs share: `g` takes a list `ref`, `gm`
takes one `mut`, `pick` returns an array by reference, `h` takes such an
array `ref`, and `S` holds a list, with a method that takes `self` `ref`
and one that takes it `read`. -/
private def lib : List String := [
  "def g(ref x: List[Int]) -> Int:",
  "    return len(x)",
  "",
  "def ga(ref x: Array[Int, 1]) -> Int:",
  "    return x[0]",
  "",
  "def gi(ref x: Int) -> Int:",
  "    return x",
  "",
  "def gm(mut x: List[Int]) -> Int:",
  "    x.append(2)",
  "    return len(x)",
  "",
  "def pick(ref a: Array[List[Int], 1]) -> ref [a] Array[List[Int], 1]:",
  "    return a",
  "",
  "def h(ref y: Array[List[Int], 1]) -> Int:",
  "    return len(y[0])",
  "",
  "@fieldwise_init",
  "struct S(Movable):",
  "    var a: List[Int]",
  "    def m(ref self) -> Int:",
  "        return len(self.a)",
  "    def r(self) -> Int:",
  "        return len(self.a)",
  ""]

/-- A function `f`, taking its parameter `param` by the convention `conv`,
whose body is `body`. -/
private def fn (conv param : String) (body : List String) : List String :=
  [s!"def f({conv}{param}):"] ++ body.map ("    " ++ ·) ++ [""]

/-- The list parameter of a function `f` that takes it by `conv`. -/
private def listFn (conv : String) : List String → List String := fn conv "w: List[Int]"

/-- The program of the declarations `extra` and a `main` that runs `body`. -/
private def prog (extra body : List String) : String :=
  "\n".intercalate (lib ++ extra ++ ["def main():"] ++ body.map ("    " ++ ·))

/-- Parses and runs the program of `extra` and `body`; a syntax error gives
`none`. -/
private def runWith (extra body : List String) : Option Outcome :=
  match parse (prog extra body) with
  | .ok p => some (run p 100000)
  | .error _ => none

/-- Whether the program of `extra` and `body` is rejected in `where_` as
the use of an invalidated reference. -/
private def staleIn (where_ : String) (extra body : List String) : Bool :=
  match runWith extra body with
  | some (.rejected ⟨w, .invalidatedReference _⟩) => w == where_
  | _ => false

private def stale (extra body : List String) : Bool := staleIn "f" extra body

private def prints (extra body : List String) (out : List String) : Bool :=
  runWith extra body == some (.finished out)

/-- The body of a `main` that passes a list variable `w` to `f`. -/
private def passList : List String := ["var w: List[Int] = [1]", "f(w)"]

/-- A `main` that passes an array of lists `v` to `f`. -/
private def passArray : List String := ["var v: Array[List[Int], 1] = [[1]]", "f(v)"]

-- A `ref` parameter passed to another invalidates no interior reference.
#guard prints (listFn "ref " ["ref r = w[0]", "var n = g(w)", "print(r, n)"]) passList ["1 1"]
#guard prints (listFn "ref " ["print(w[0], g(w))"]) passList ["1 1"]
#guard prints (listFn "ref " ["ref r = w", "ref s = r[0]", "var n = g(r)", "print(s, n)"])
  passList ["1 1"]
#guard prints (listFn "ref " ["ref r = w", "ref s = w[0]", "var n = g(r)", "print(s, n)"])
  passList ["1 1"]
#guard prints (listFn "ref " ["ref r = w", "ref s = r", "ref t = s[0]", "var n = g(s)",
  "print(t, n)"]) passList ["1 1"]
-- Nor does a `ref` binding to the whole list.
#guard prints (listFn "ref " ["ref r = w", "var n = g(w)", "print(r, n)"]) passList ["[1] 1"]
-- Nor a field of a `ref` parameter's struct, or a `ref self` method.
#guard prints (fn "ref " "s: S" ["ref r = s.a[0]", "var n = g(s.a)", "print(r, n)"])
  ["var s = S([1])", "f(s)"] ["1 1"]
#guard prints (fn "ref " "s: S" ["ref r = s.a[0]", "var n = s.m()", "print(r, n)"])
  ["var s = S([1])", "f(s)"] ["1 1"]
-- Nor a call that returns a reference with such an origin.
#guard prints (fn "ref " "v: Array[List[Int], 1]" ["ref r = v[0][0]", "var n = h(pick(v))",
  "print(r, n)"]) passArray ["1 1"]
#guard prints (fn "ref " "v: Array[List[Int], 1]" ["print(v[0][0], h(pick(v)))"]) passArray ["1 1"]
-- Nor a `mut` parameter passed `ref`.
#guard prints (listFn "mut " ["ref r = w[0]", "var n = g(w)", "print(r, n)"]) passList ["1 1"]
-- A `ref` parameter is no place to pass `mut`: it may not be changed.
#guard match runWith (listFn "ref " ["var n = gm(w)", "print(n)"]) passList with
  | some (.rejected ⟨"f", .immutablePlace _⟩) => true
  | _ => false

-- A `read` parameter, a reference to a whole list, an array, an `Int` and a
-- `read self` receiver invalidate no interior reference.
#guard prints (listFn "" ["ref r = w[0]", "var n = g(w)", "print(r, n)"]) passList ["1 1"]
#guard prints (listFn "" ["print(w[0], g(w))"]) passList ["1 1"]
#guard prints (fn "ref " "w: Array[Int, 1]" ["ref r = w[0]", "var n = ga(w)", "print(r, n)"])
  ["var w: Array[Int, 1] = [1]", "f(w)"] ["1 1"]
#guard prints (fn "ref " "w: Int" ["ref r = w", "var n = gi(w)", "print(r, n)"])
  ["var w: Int = 1", "f(w)"] ["1 1"]
#guard prints (fn "ref " "s: S" ["ref r = s.a[0]", "var n = s.r()", "print(r, n)"])
  ["var s = S([1])", "f(s)"] ["1 1"]

end MojoGrimoireTest.Parse.RefParamChanges
