import MojoGrimoire.Driver.Main

/-!
What the driver does with a program that a test writes as one text: the
lines that it prints, or why there are none to compare. Tests of whole
programs share these definitions, so that no test module has its own copy of
the reader, the fuel or the name of an error.

A test that tells an error by its class alone opens
`MojoGrimoireTest.SourceText`. One that also tells the declaration that the
error is in opens `MojoGrimoireTest.SourceText.InDeclaration`, and no more:
both give `result`, `prints` and `rejected`.
-/

namespace MojoGrimoireTest.SourceText

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- Why a program has no printed lines to compare. -/
inductive Unprinted where
  /-- It is rejected, when it is read or when it starts to run. -/
  | rejected (r : Rejection)
  /-- It is a syntax error, with this message. -/
  | syntax (message : String)
  /-- It uses a construct outside the subset, named by this message. -/
  | outside (message : String)
  /-- Its run stops before its end. -/
  | stopped

/-- What the program `source` prints, once read as the driver reads it and
run, or why it prints nothing to compare. -/
def printed (source : String) : Except Unprinted (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (.rejected r)
  | .error (.syntax e) => .error (.syntax e.message)
  | .error (.outside o) => .error (.outside o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => .error (.rejected r)
    | .finished out => .ok out
    | _ => .error .stopped

/-- What the program `source` prints, or the class of its error. -/
def result (source : String) : Except String (List String) :=
  (printed source).mapError fun
    | .rejected r => CheckError.className r.error
    | .syntax message => s!"syntax: {message}"
    | .outside message => s!"outside: {message}"
    | .stopped => "stopped"

/-- Whether the program `source` prints the lines `out`. -/
def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

/-- Whether the program `source` has the error `error`. -/
def rejected (source error : String) : Bool :=
  match result source with
  | .error e => e == error
  | .ok _ => false

namespace InDeclaration

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
def result (source : String) : Except (String × String) (List String) :=
  (printed source).mapError fun
    | .rejected r => (CheckError.className r.error, r.decl)
    | .syntax message => ("syntax", message)
    | .outside message => ("outside", message)
    | .stopped => ("stopped", "")

/-- Whether the program `source` prints the lines `out`. -/
def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

/-- Whether the program `source` has the error `error` in the declaration
`decl`. -/
def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

end InDeclaration

private def two := "def main():\n    print(1)\n    print(2)\n"
private def unknown := "def f():\n    print(x)\ndef main():\n    f()\n"
private def asserted := "def main():\n    comptime assert 1 > 2\n    print(1)\n"
private def removed := "fn main():\n    print(1)\n"
private def removedMessage := "`fn` has been removed; use `def` instead"
private def outSelf := "def f(out self: Int):\n    self = 1\ndef main():\n    pass\n"
private def endless := "def main():\n    print(1)\n    while True:\n        pass\n"

-- A program that runs to its end gives its lines, and no other lines.
#guard result two matches .ok ["1", "2"]
#guard prints two ["1", "2"]
#guard !prints two ["1"]
#guard !rejected two "unknownVariable"
#guard InDeclaration.result two matches .ok ["1", "2"]
#guard InDeclaration.prints two ["1", "2"]
#guard !InDeclaration.prints two ["2", "1"]
#guard !InDeclaration.rejected two "unknownVariable" "main"

-- A program rejected when it starts to run gives the class of its error, and
-- the declaration that the error is in.
#guard result unknown matches .error "unknownVariable"
#guard rejected unknown "unknownVariable"
#guard !rejected unknown "typeMismatch"
#guard !prints unknown []
#guard InDeclaration.result unknown matches .error ("unknownVariable", "f")
#guard InDeclaration.rejected unknown "unknownVariable" "f"
#guard !InDeclaration.rejected unknown "unknownVariable" "main"
#guard !InDeclaration.rejected unknown "typeMismatch" "f"
#guard !InDeclaration.prints unknown []

-- So does one rejected when it is read, for its compile-time code.
#guard rejected asserted "violatedConstraint"
#guard !prints asserted ["1"]
#guard InDeclaration.rejected asserted "violatedConstraint" "main"
#guard !InDeclaration.rejected asserted "violatedConstraint" ""

-- A syntax error and a construct outside the subset are told apart, each
-- with its message.
#guard rejected removed s!"syntax: {removedMessage}"
#guard !rejected removed removedMessage
#guard !rejected removed s!"outside: {removedMessage}"
#guard InDeclaration.rejected removed "syntax" removedMessage
#guard !InDeclaration.rejected removed "outside" removedMessage
#guard rejected outSelf s!"outside: {outsideOutSelf}"
#guard !rejected outSelf s!"syntax: {outsideOutSelf}"
#guard InDeclaration.rejected outSelf "outside" outsideOutSelf
#guard !InDeclaration.rejected outSelf "syntax" outsideOutSelf

-- A run that stops before its end gives none of the lines printed so far.
#guard result endless matches .error "stopped"
#guard !prints endless ["1"]
#guard !rejected endless "syntax: stopped"
#guard InDeclaration.result endless matches .error ("stopped", "")
#guard !InDeclaration.prints endless ["1"]

end MojoGrimoireTest.SourceText
