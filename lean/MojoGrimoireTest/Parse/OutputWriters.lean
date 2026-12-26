import MojoGrimoire.Driver.Main

/-!
Tests of what goes to an output piece by piece, of devices, of methods named without a call
(#1821) and of a `try` that nothing follows (#1918). The rules are checked by the probes
`named_methods*`, `output_*`, `devices` and `read_numbers` of `tests/sweep/input/`, and
`unhandled_try` and `dead_loops` of `tests/sweep/typed-errors/`; this is one test of each
part. Each verdict is the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.OutputWriters

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver MojoGrimoire.Core

/-- What the program `source` prints when `input` is its standard input, or the class of
its error. -/
private def result (source : String) (input : String := "") : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error (.syntax e) => .error s!"syntax: {e.message}"
  | .error (.outside o) => .error s!"outside: {o.message}"
  | .ok prog => match (runIn prog { input := input.toUTF8 } 100000).1 with
    | .rejected r => .error (CheckError.className r.error)
    | .finished out => .ok out
    | .outside .. => .error "outside"
    | .failed .. => .error "failed"

private def prints (source : String) (out : List String) (input : String := "") : Bool :=
  (result source input).toOption == some out

private def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

/-- A struct whose `write_to` prints between its two pieces, and a `main` with `body`. -/
private def noisy (body : String) : String := "from std.sys import stdout
struct P(Writable):
    def __init__(out self): pass
    def write_to(self, mut w: Some[Writer]):
        w.write(\"a\")
        print(\"x\", end=\"\")
        w.write(\"b\")
def main() raises:
    var o = stdout
    " ++ body

-- An output gets each piece at once, and a `print` to it gets the whole text.
#guard prints (noisy "o.write(P(), \"\\n\")") ["axb"]
#guard prints (noisy "print(P(), file=o)") ["xab"]

-- The bytes of a character may come one by one, but not be left unfinished.
#guard prints (noisy "o.write_bytes([Byte(195)])\n    o.write_bytes([Byte(169), 10])") ["é"]
#guard !(prints (noisy "o.write_bytes([Byte(195)])") [""])
#guard !(prints (noisy "o.write_bytes([Byte(195)])\n    print(1)") ["1"])

/-- A `main` with a file `g` that is open only for reading, which `w` writes to. -/
private def onlyRead (w body : String) : String := s!"def show(mut w: Some[Writer]): {w}
def main() raises:
    var f = open(\"o.txt\", \"w\")
    f.write(\"0123456789\")
    f^.close()
    var g = open(\"o.txt\", \"r\")
    {body}"

-- `write` on such a file loses the text, and `write_string` ends the program.
#guard prints (onlyRead "w.write(\"a\", 1)" "show(g)\n    print(\"b\")") ["b"]
#guard !(prints (onlyRead "w.write_string(\"a\")" "show(g)\n    print(\"b\")") ["b"])

-- `read` fills a list of any numbers with bytes, the lowest first.
#guard prints (onlyRead "pass" "var b = List[Int32](length=3, fill=-1)\n    print(g.read(b), b)")
  ["10 [858927408, 926299444, -50888]"]

-- `/dev/null` is empty and keeps nothing; `/dev/stdin` is what `input` reads.
#guard prints "def main() raises:
    var f = open(\"/dev/null\", \"w\")
    f.write(\"abc\")
    print(repr(open(\"/dev/null\", \"r\").read()), f.seek(3))" ["'' 0"]
#guard prints "def main() raises:
    print(input())
    print(repr(open(\"/dev/stdin\", \"r\").read()))" ["a", "'b\\nc\\n'"] "a\nb\nc\n"

/-- A `main` with a value `s` of a struct with one method `m` and two methods `n`. -/
private def methods (body : String) (before := "") : String := "struct S:
    def __init__(out self): pass
    def m(self) -> Int: return 1
    def n(self) -> Int: return 1
    def n(self, x: Int) -> Int: return x
" ++ before ++ "def main():
    var s = S()
    " ++ body

-- A method named without a call is an error of its own, or an argument that does not fit.
#guard rejected (methods "var x = s.m") "unsupportedBoundMethod"
#guard rejected (methods "var x = s.n") "ambiguousCall"
#guard rejected (methods "f(s.m)" "def f(x: Int): pass\n") "typeMismatch"

-- The names of the outputs are constants.
#guard rejected "from std.sys import stdout\ndef main():\n    stdout += 1" "immutablePlace"

/-- A program with a function that may raise, and a `main` with a `try` around `body` and
then `after`. -/
private def tries (body after : String) : String := s!"def ra() raises: pass
def main():
    try:
        {body}
    {after}"

/-- The class of the first error of a program that has a syntax error, or `syntax`. -/
private def firstError (source : String) : String :=
  match joinFiles ⟨[(["main"], .file source)], ["main"]⟩ with
  | .error _ => "syntax"
  | .ok j =>
    let named (r : Rejection) := if ((unknownName r.error).bind j.errorOf).isSome then "syntax" else CheckError.className r.error
    match j.parse with
    | .error (.rejected r) => named r
    | .error _ => "syntax"
    | .ok prog => match run prog 1000 with
      | .rejected r => named r
      | _ => ""

-- Nothing catches what the block of a `try` raises when no handler follows.
#guard firstError (tries "ra()" "else:\n        pass") == "raisingCall"
#guard firstError (tries "x.f()" "print(1)") == "unknownVariable"
#guard firstError (tries "print(1)" "else:\n        ra()") == "syntax"

-- After a loop in a handler that no error reaches, no variable has a value.
#guard rejected "@fieldwise_init
struct EA(Writable):
    var n: Int
@fieldwise_init
struct EB(Writable):
    var n: Int
def main():
    try:
        raise EA(5)
    except EA:
        pass
    except EB:
        var t = 1
        while True:
            break
        print(t)" "uninitializedUse"

end MojoGrimoireTest.Parse.OutputWriters
