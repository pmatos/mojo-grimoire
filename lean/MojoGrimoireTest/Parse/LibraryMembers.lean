import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of the members of the types of the library, named on the type (#1039, #1597):
those of `List`, and a method that a variable, a list or a tuple keeps. Each verdict is
the pinned compiler's.
-/

namespace MojoGrimoireTest.Parse.LibraryMembers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

#guard unknownName "y" == .unknownVariable "y"

private def outcome (lines : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate lines) with
  | .ok prog => some (run prog 100000)
  | .error (.rejected r) => some (.rejected r)
  | .error _ => none

private def inMain (body : List String) : List String :=
  "def main():" :: body.map ("    " ++ ·)

private def rejects (body : List String) (e : CheckError) : Bool :=
  outcome (inMain body) == some (.rejected ⟨"main", e⟩)

private def missing : CheckError := .unknownAttribute "List" "x"

-- A missing attribute, in every position.
#guard rejects ["List.x = 1"] missing
#guard rejects ["List.x += 1"] missing
#guard rejects ["List.x -= 1"] missing
#guard rejects ["List.x *= 1"] missing
#guard rejects ["print(List.x)"] missing
#guard rejects ["_ = List.x"] missing
#guard rejects ["var a = List.x"] missing
#guard rejects ["ref r = List.x"] missing
#guard rejects ["List.x()"] missing
#guard rejects ["print(List.x(1))"] missing
#guard rejects ["if List.x:", "    pass"] missing
#guard rejects ["while List.x:", "    pass"] missing
#guard rejects ["var a = List.x^"] missing
#guard rejects ["var a = List.x.copy()"] missing
#guard rejects ["List.x.y = 1"] missing
#guard rejects ["List.x[0] = 1"] missing
#guard rejects ["List.x.y[0] = 1"] missing
#guard rejects ["var a = [1]", "print(a[List.x])"] missing
#guard rejects ["print([List.x])"] missing
#guard rejects ["print(-List.x)"] missing

-- As a `mut` argument, as a receiver and after `return`.
#guard outcome ["def g(mut a: Int):", "    pass", "def main():", "    g(List.x)"]
  == some (.rejected ⟨"main", missing⟩)
#guard rejects ["List.x.append(1)"] missing
#guard rejects ["List.x^"] missing
#guard rejects ["return", "List.x = 1"] missing
#guard rejects ["var List = List.x"] missing
#guard outcome ["def f() -> Int:", "    return List.x", "def main():", "    pass"]
  == some (.rejected ⟨"f", missing⟩)

-- The order of errors.
#guard rejects ["List.x = zz"] missing
#guard rejects ["List.x += zz"] missing
#guard rejects ["print(zz)", "List.x = 1"] (.unknownVariable "zz")
#guard rejects ["print(zz, List.x)"] (.unknownVariable "zz")
#guard rejects ["var a = zz + List.x"] (.unknownVariable "zz")
#guard rejects ["print(List.x, zz)"] missing
#guard rejects ["print(List.x + zz)"] missing
#guard rejects ["List.x(zz)"] missing
#guard rejects ["None = List.x"] missing

-- A member that is assigned to.
#guard ["copy", "append", "__len__"].all fun a =>
  let e : CheckError := .immutablePlace (.field (.var "List") a)
  ["=", "+=", "-=", "*="].all (fun op => rejects [s!"List.{a} {op} 1"] e) &&
    rejects [s!"List.{a} = zz"] e

-- A variable hides the type, in its scope only.
#guard rejects ["var List = 1", "List.x = 1"] (.unknownAttribute "Int" "x")
#guard rejects ["if True:", "    var List = 1", "List.x = 1"] missing
#guard outcome ["def f(List: Int):", "    print(List.x)", "def main():", "    f(1)"]
  == some (.rejected ⟨"f", .unknownAttribute "Int" "x"⟩)
#guard outcome ["@fieldwise_init", "struct P(Copyable):", "    var x: Int",
    "def f(List: P) -> Int:", "    return List.x", "def main():", "    print(f(P(3)))"]
  == some (.finished ["3"])

-- In the body of a struct's method and destructor.
#guard outcome ["struct P:", "    def __init__(out self):", "        pass",
    "    def m(self):", "        print(List.x)", "def main():", "    pass"]
  == some (.rejected ⟨"P.m", missing⟩)

-- The type alone, and a member that has no value without a list or its elements.
#guard rejects ["_ = List.T"] (.arityMismatch "List" 1 0)
#guard rejects ["List.T = 1"] (.arityMismatch "List" 1 0)
#guard rejects ["List._len = 1"] (.unknownVariable "List")
#guard rejects ["List = 1"] (.immutablePlace (.var "List"))

private def finishes (body : List String) (out : List String) : Bool :=
  outcome (inMain body) == some (.finished out)

-- A method of `List` lacks the parameters that the name lacks.
#guard finishes ["_ = List.copy"] []
#guard rejects ["List.copy()"] (.arityMismatch "copy" 1 0)
#guard rejects ["var a = List.append"] (.arityMismatch "List" 1 0)
#guard rejects ["List.append[0] = 1"] (.immutablePlace (.field (.var "List") "append"))
#guard rejects ["List.copy.y = 1"] (.unknownAttribute (typeValueName (methodValueOf "List" "copy")) "y")
#guard finishes ["var a = List[Int].append", "print(1)"] ["1"]

-- A variable, a list and a tuple keep a method of a type.
#guard finishes ["var a = Int.copy", "var b = a", "var c = (a, 1)", "var d = [a, b]", "print(c[1], len(d))"] ["1 2"]
#guard rejects ["var a = Int.copy", "print(a[0])"] (.notAList (.struct (typeValueName (methodValueOf "Int" "copy"))))
#guard rejects ["print(Int.copy[0])"] (.arityMismatch "Int.copy" 0 1)
#guard rejects ["Int.copy[0] = 1"] (.immutablePlace (.field (.var "Int") "copy"))
#guard rejects ["_ = String.__len__"] .ambiguousStringLength
#guard rejects ["String.__len__ = 1"] (.immutablePlace (.field (.var "String") "__len__"))

-- The type of the lanes.
#guard finishes ["print(Int.dtype, SIMD[DType.int8, 4].dtype)"] ["int int8"]

-- What a text converts to.
#guard finishes ["var x: CallingConvention = \"C\"", "print(1)"] ["1"]
#guard rejects ["var x = CallingConvention()"] (.noMatchingInit (.struct "CallingConvention"))

-- A name declared again: the errors of the value's own type come first.
#guard ["\"ab\".format", "s.upper", "g"].all fun e =>
  outcome ["def g():", "    pass", "def main():", "    var s = \"x\"", "    var f = 1", "    var f = " ++ e]
    == some (.rejected ⟨"main", .duplicate "f"⟩)
#guard rejects ["var f = 1", "var f = max"] (.ambiguousCall "max")

-- The name alone is a value of a type of its own (#1597).
#guard rejects ["print(List)"] (.notPrintable (.struct "AnyStruct[List[_]]"))

end MojoGrimoireTest.Parse.LibraryMembers
