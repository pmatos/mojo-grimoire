import MojoGrimoireTest.Parse.HiddenTypes
import MojoGrimoireTest.Parse.RangeProgram

/-!
Scalar subscripts of local variables in the position of a type (#1522).
The source of the index determines the first error. Use the same
declarations and exact diagnostics as the other name-hiding cases.
-/

namespace MojoGrimoireTest.Parse.DynamicSubscripts

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse
open MojoGrimoireTest.Parse.HiddenTypes

-- A literal or a sum on a hidden collection name is still a value
-- subscript in a type position. Its own errors precede the outer getter.
private def indexed (line : String) : List String :=
  ["var List = 5", "var Array = range(5)", "var i = 1", line]

private def indexedAs (index : String) : List String :=
  indexed s!"var x: Array[List[{index}], 1]"

#guard rejects (indexedAs "1") (.valueAsType "List")
#guard rejects (indexedAs "False") (.typeMismatch .int .unknown)
#guard rejects (indexedAs "missing + 1") (.unknownVariable "missing")
#guard rejects (indexedAs "i + missing") (.unknownVariable "missing")
#guard rejects (indexedAs "True + 1") (.missingMethod .bool "__add__")
#guard rejects (indexedAs "i + True") (.typeMismatch .int .unknown)
#guard rejects (indexedAs "P + 1") (.missingMethod .unknown "__add__")
#guard rejects (indexedAs "-P") (.missingMethod .unknown "__neg__")
#guard rejects (indexedAs "(P)") (.typeMismatch .int .unknown)
#guard rejects (indexedAs "Int + 1") (.typeMismatch .int .unknown)
#guard rejects (indexedAs "1 + P") (.noMatchingMethod "__add__")
#guard rejects (indexedAs "1 + Int") (.noMatchingMethod "__add__")
#guard rejects ["var List = 5", "var P = 2", "var x: List[P + 1]"] (.valueAsType "List")
#guard rejectsIn "f" ["def f(Int: Int):", "    var List = 5", "    var x: List[-Int]"]
  ["pass"] (.valueAsType "List")
#guard rejects (indexedAs "1 + i") (.valueAsType "List")
#guard rejects (indexedAs "-i") (.valueAsType "List")
#guard rejects (indexed "print(Array[List[1 + i], 1])") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "print(Array[List[i + missing], 1])") (.unknownVariable "missing")
#guard rejects (indexed "var x: Array[True, 1]") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "var x: Array[i + 1, 1]") (.valueAsType "Array")
#guard rejects (indexed "print(Array[i + 1, 1])") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "var x: Array[-1 + 1, 1]") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "var x: Array[(i), 1]") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "var x: Array[1 + 2 * 3, 1]") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "var x: Array[(i + 1) + 2, 1]") (.valueAsType "Array")
#guard rejects (indexedAs "-(-i)") (.valueAsType "List")
#guard rejects (indexedAs "1 + i + 1") (.valueAsType "List")
#guard rejects (indexed "print(Array[List[2 * i], 1])") (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexed "var x: List[-1]") (.valueAsType "List")
#guard rejects ["var i = 1", "ref List = i", "var x: List[1]"] (.valueAsType "List")
#guard rejects ["var i = 1", "ref List = i", "var x: List[missing + 1]"] (.valueAsType "List")
#guard rejectsIn "f" ["def f(List: Int, x: List[1]):", "    pass"] ["pass"] (.valueAsType "List")
#guard rejectsIn "f" ["def f(List: Int) -> List[1]:", "    return 3"] ["pass"] (.valueAsType "List")
#guard rejectsIn "f" ["def f(List: Int):", "    var List = 5", "    var x: List[1]"]
  ["pass"] (.duplicate "List")
#guard rejects ["var x: def(List: Int, x: List[1]) thin -> Int"] (.valueAsType "List")
#guard rejects ["var x: def(List: Int) thin -> List[1]"] (.valueAsType "List")
#guard rejects ["var x: def(List: Int, f: def(i: Int) thin -> List[1]) thin -> Int"]
  (.valueAsType "List")
#guard rejectsIn "Box" ["struct Box(Movable):", "    var f: def(List: Int) thin -> List[True]"]
  ["pass"] (.typeMismatch .int .unknown)

-- A dynamic computation in a type position precedes the conversion
-- that a constant must pass. In a value position it still has to fit.
private def boolGetter : List String := [
  "@fieldwise_init", "struct S(Movable):", "    var x: Int",
  "    def __getitem__(self, i: Bool) -> Int:", "        return self.x"]

private def getterType (arg : String) : List String :=
  ["var List = S(1)", "var Array = 5", "var i = 1", s!"var x: Array[List[{arg}], 1]"]

#guard rejectsIn "main" boolGetter (getterType "i + 1") (.valueAsType "List")
#guard rejectsIn "main" boolGetter (getterType "1") (.typeMismatch .int .unknown)
#guard rejectsIn "main" boolGetter (getterType "missing + 1") (.unknownVariable "missing")

-- Ordinary subscripts are expressions, including a literal, a sum, or a
-- reference. Leaving the block restores the collection type.
#guard prints [] ["if True:", "    var List = [5, 6]", "    var i = 0",
  "    ref first = List[0]", "    print(first, List[i + 1])", "var y: List[Int] = [7]",
  "print(y[0])"] ["5 6", "7"]

#guard ["True", "0x2a", "-42", "1 + i", "i+1", "(i + 2) * 3", "-(-i)"].all fun s =>
  RangeProgram.roundTrip (indexedAs s)
#guard RangeProgram.roundTrip (indexed "print(Array[List[1 + i], 1])")
#guard RangeProgram.roundTrip (indexed "print(List[1], List[i + 1])")

-- A bare collection name can itself be the index. Parentheses do
-- not turn a variable into a type.
#guard rejects ["var List = 5", "var Array = 1", "var x: List[Array]"] (.valueAsType "Array")
#guard rejects ["var List = 5", "var Array = 1", "var x: List[(Array)]"] (.valueAsType "List")
#guard rejects ["var List = 5", "var Array = 1", "var x: Array[List, 1]"]
  (.arityMismatch "__getitem__" 1 2)
#guard rejects ["var List = 5", "var x: List[List]"] (.valueAsType "List")
#guard RangeProgram.roundTrip (indexed "var x: List[Array]")

-- A parameter inside a function type hides an outer reference of
-- the same name. The old binding is still a reference outside.
#guard rejects ["var i = 1", "ref List = i", "var x: def(List: Int) thin -> List[True]"]
  (.typeMismatch .int .unknown)
#guard rejects ["var i = 1", "ref List = i", "var x: def(List: Int) thin -> List[missing + 1]"]
  (.unknownVariable "missing")
#guard rejects ["var i = 1", "ref Array = i", "var x: def(Array: Int) thin -> Array[Int, 1]"]
  (.arityMismatch "__getitem__" 1 2)

-- A getter's out result is not an index. The same Boolean conversion
-- applies when the result is written as an extra parameter.
private def outGetter : List String := [
  "@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    def __getitem__(self, i: Bool, out r: Int):", "        r = self.x"]

#guard rejectsIn "main" outGetter (getterType "True") (.valueAsType "List")
#guard rejectsIn "main" outGetter (getterType "1") (.typeMismatch .int .unknown)
#guard rejectsIn "main" outGetter ["var List = S(1)", "var Array = 5",
  "print(Array[List[True], 1])"] (.arityMismatch "__getitem__" 1 2)
#guard prints outGetter ["var List = S(1)", "print(List[True])"] ["1"]

private def operators : List String := [
  "@fieldwise_init", "struct T(Movable):", "    var n: Int",
  "    def __add__(self, k: Int) -> Int:", "        return self.n + k",
  "    def __neg__(self) -> Int:", "        return -self.n"]

private def reflected : List String := operators ++
  ["    def __radd__(self, k: Int) -> Int:", "        return self.n + k"]

#guard rejectsIn "main" operators ("var t = T(1)" :: indexedAs "t + 1") (.valueAsType "List")
#guard rejectsIn "main" operators ("var t = T(1)" :: indexedAs "-t") (.valueAsType "List")
#guard rejectsIn "main" operators ("var t = T(1)" :: indexedAs "t + True")
  (.typeMismatch .int .unknown)
#guard rejectsIn "main" operators ("var t = T(1)" :: indexedAs "t - 1")
  (.missingMethod .unknown "__sub__")
#guard rejectsIn "main" operators ("var t = T(1)" :: indexedAs "1 + t")
  (.noMatchingMethod "__add__")
#guard rejectsIn "main" reflected ("var t = T(1)" :: indexedAs "1 + t") (.valueAsType "List")
#guard rejectsIn "main" operators ("var t = T(1)" :: indexed "print(Array[List[t + 1], 1])")
  (.arityMismatch "__getitem__" 1 2)
#guard rejects (indexedAs "1 + True") (.noMatchingMethod "__add__")
#guard rejects (indexedAs "True + missing") (.unknownVariable "missing")
#guard rejects (indexedAs "(i + 1) * False") (.valueAsType "List")
#guard rejects (indexed "print(Array[List[(i + 1) * False], 1])") (.typeMismatch .int .unknown)
#guard rejects (indexedAs "(i + 1) * missing") (.valueAsType "List")
#guard rejects (indexedAs "(i + 1) * (True + 1)") (.valueAsType "List")
#guard rejects (indexedAs "True * (i + 1)") (.valueAsType "List")
#guard rejects (indexedAs "missing + (i + 1)") (.unknownVariable "missing")
#guard rejects (indexedAs "(True + 1) * (i + 1)") (.missingMethod .bool "__add__")
#guard rejects (indexedAs "(i) * False") (.typeMismatch .int .unknown)
#guard rejects (indexedAs "(2 + 1) * False") (.noMatchingMethod "__mul__")
#guard rejects (indexed "print(Array[List[(i + 1) * missing], 1])") (.unknownVariable "missing")

-- A declared method is checked at its first use, before its result
-- can become a dynamic index. Operator arity includes the receiver.
private def withMethod (signature : String) : List String := [
  "@fieldwise_init", "struct U(Copyable):", "    var m: Int",
  s!"    def {signature} -> Int:", "        return 2"]

private def operatorUse (signature index : String) (e : CheckError) : Bool :=
  rejectsIn "main" (withMethod signature) ("var u = U(1)" :: indexedAs index) e

#guard operatorUse "__neg__(self, k: Int)" "-u" (.arityMismatch "__neg__" 1 2)
#guard operatorUse "__add__(self)" "u + 1" (.arityMismatch "__add__" 2 1)
#guard operatorUse "__radd__(self)" "1 + u" (.arityMismatch "__radd__" 2 1)
#guard rejectsIn "main" (withMethod "__getitem__(self)") ["var List = U(1)", "var x: List[1]"]
  (.arityMismatch "__getitem__" 0 1)
#guard rejectsIn "main" (withMethod "__getitem__(self, a: Int, b: Int)")
  ["var List = U(1)", "var Array = 5", "var x: Array[List[1], 1]"]
  (.arityMismatch "__getitem__" 2 1)
#guard rejectsIn "main" (withMethod "__getitem__(self, a: Int, b: Int)")
  ["var List = U(1)", "var Array = 5", "print(Array[List[True], 1])"]
  (.arityMismatch "__getitem__" 2 1)
#guard rejectsIn "main" (withMethod "__getitem__(self)") ["var List = U(1)", "var x: List[missing]"]
  (.unknownVariable "missing")

-- A declared method resolves at first lookup. The getter signature
-- precedes the index. An operator follows both its operands.
#guard operatorUse "__neg__(self, k: Missing)" "-u" (.unknownVariable "Missing")
#guard operatorUse "__add__(self, k: Missing)" "u + 1" (.unknownVariable "Missing")
#guard operatorUse "__add__(self, k: Missing)" "u + missing" (.unknownVariable "missing")
#guard rejectsIn "main" ["@fieldwise_init", "struct U(Copyable):", "    var m: Int",
  "    def __neg__(self) -> Missing:", "        return 2"]
  ("var u = U(1)" :: indexedAs "-u") (.unknownVariable "Missing")
#guard rejectsIn "main" (withMethod "__getitem__(self, k: Missing)")
  ["var List = U(1)", "var x: List[1]"] (.unknownVariable "Missing")
#guard rejectsIn "main" (withMethod "__getitem__(self, k: Missing)")
  ["var List = U(1)", "var x: List[True + 1]"] (.unknownVariable "Missing")
#guard rejectsIn "main" (withMethod "__getitem__(self, k: Missing)")
  ["var List = U(1)", "var Array = 5", "print(Array[List[1], 1])"]
  (.unknownVariable "Missing")

-- A stored function value may rename its immediate parameters.
-- Only a function name can widen a convention.
private def functionIndex (actual expected : String) (e : CheckError) : Bool :=
  let getter := withMethod s!"__getitem__(self, h: def({expected}) thin -> Int)"
  rejectsIn "g" (getter ++ [s!"def g(List: U, h: def({actual}) thin -> Int):",
    "    var x: List[h]"]) ["pass"] e

#guard functionIndex "Int" "mut Int" (.typeMismatch .int .unknown)
#guard functionIndex "mut Int" "Int" (.typeMismatch .int .unknown)
#guard functionIndex "a: Int" "b: Int" (.valueAsType "h")

-- The first diagnostic survives a surrounding type application
-- along with its original name and, for arity, both counts.
#guard
  let errors : List CheckError := [.unknownVariable "Missing", .valueAsType "List",
    .missingMethod .bool "__neg__", .noMatchingMethod "__add__", .arityMismatch "__neg__" 1 2,
    .immutablePlace (.var "U.__add__"), .duplicate "k", .recursiveStruct "U",
    .invalidSelf "__getitem__", .invalidReturn "__add__", .invalidConvention "__sub__",
    .invalidOrigin "__getitem__", .escapingReference "__getitem__"]
  errors.all fun e =>
    annotationError { structs := [], funs := [] } (.list (indexErrorType e)) == some e
#guard
  let bad := Ty.fn (.cons (some "a") .read .int (.cons none .read .int .nil)) .int false
  typeNameError { structs := [], funs := [] } (indexErrorType (.invalidType bad)) ==
    some (.invalidType bad)

-- A mutable parameter still requires a writable operand. Both a
-- read parameter and a temporary fail, and a local variable fits.
private def readOperand (signature index : String) (e : CheckError) : Bool :=
  rejectsIn "g" (withMethod signature ++ ["def g(u: U, k: Int):", "    var List = 5",
    s!"    var x: List[{index}]"]) ["g(U(1), 1)"] e

#guard readOperand "__neg__(mut self)" "-u" (.immutablePlace (.var "u"))
#guard readOperand "__add__(mut self, k: Int)" "u + 1" (.immutablePlace (.var "u"))
#guard readOperand "__add__(self, mut k: Int)" "u + k" (.immutablePlace (.var "k"))
#guard readOperand "__add__(self, mut k: Int)" "u + 1" (temporaryPassedMut "U.__add__")
#guard operatorUse "__neg__(mut self)" "-u" (.valueAsType "List")
#guard operatorUse "__add__(mut self, k: Int)" "u + 1" (.valueAsType "List")
#guard operatorUse "__add__(self, mut k: Int)" "u + i" (.valueAsType "List")

private def mutNeg : List String := withMethod "__neg__(mut self)"

#guard rejectsIn "g" (mutNeg ++ ["def g(u: U, List: Int, x: List[-u]):", "    pass"])
  ["pass"] (.immutablePlace (.var "u"))
#guard rejectsIn "g" (mutNeg ++ ["def g(u: U, List: Int) -> List[-u]:", "    return 0"])
  ["pass"] (.immutablePlace (.var "u"))
#guard rejectsIn "g" (mutNeg ++ ["def g(var u: U, List: Int) -> List[-u]:", "    return 0"])
  ["pass"] (.valueAsType "List")
#guard rejectsIn "main" mutNeg ["var x: def(u: U, List: Int) thin -> List[-u]"]
  (.immutablePlace (.var "u"))
#guard rejectsIn "main" mutNeg ["var x: def(mut u: U, List: Int) thin -> List[-u]"]
  (.valueAsType "List")

private def mutIndex : List String := withMethod "__getitem__(self, mut i: Int)"

#guard rejectsIn "main" mutIndex ["var List = U(1)", "var x: List[1]"]
  (temporaryPassedMut "U.__getitem__")
#guard rejectsIn "main" mutIndex ["var List = U(1)", "var i = 1", "var x: List[i]"]
  (.valueAsType "i")
#guard rejectsIn "g" (mutIndex ++ ["def g(i: Int):", "    var List = U(1)", "    var x: List[i]"])
  ["pass"] (.immutablePlace (.var "i"))
#guard rejectsIn "g" (withMethod "__getitem__(mut self, i: Int)" ++
  ["def g(List: U):", "    var x: List[1]"]) ["pass"] (.immutablePlace (.var "List"))

-- Self names the current struct even where an integer variable hides
-- its name. A longer identifier containing Self is an ordinary name.
private def method (index : String) : List String := [
  "@fieldwise_init", "struct S(Movable):", "    var n: Int",
  "    def f(self):", "        var S = 1", "        var Selfish = 2", "        var List = 5",
  s!"        var x: List[{index}]"]

#guard rejectsIn "S.f" (method "(Self)") ["pass"] (.typeMismatch .int .unknown)
#guard rejectsIn "S.f" (method "Self + 1") ["pass"] (.missingMethod .unknown "__add__")
#guard rejectsIn "S.f" (method "Self + Selfish") ["pass"] (.missingMethod .unknown "__add__")
#guard rejectsIn "S.f" (method "Selfish + S") ["pass"] (.valueAsType "List")
#guard Ty.withSelf "S" (.struct "Selfish+S") == .struct "Selfish+S"
#guard
  let owned := Ty.withSelf "S" (.struct "Self+1")
  owned != .struct "Self+1" && Ty.withSelf "U" owned == owned
#guard RangeProgram.roundTrip (indexedAs "Self + 1")

-- A field's function type has its own parameters. Its receiver is
-- hidden only in the result, where Self still denotes the struct.
private def fieldWithIndex (index : String) : List String :=
  ["@fieldwise_init", "struct S(Movable):", s!"    var x: def(List: Int) thin -> List[{index}]"]

#guard rejectsIn "S" (fieldWithIndex "Self") ["pass"] (.typeMismatch .int .unknown)
#guard rejectsIn "S" (fieldWithIndex "(Self)") ["pass"] (.typeMismatch .int .unknown)
#guard rejectsIn "S" (fieldWithIndex "Self + 1") ["pass"] (.missingMethod .unknown "__add__")
#guard rejectsIn "S" (fieldWithIndex "1 + Self") ["pass"] (.noMatchingMethod "__add__")

end MojoGrimoireTest.Parse.DynamicSubscripts
