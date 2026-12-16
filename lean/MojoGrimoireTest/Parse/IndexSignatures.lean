import MojoGrimoireTest.Parse.HiddenTypes

/-!
Member signatures reached by a hidden collection application (#1522).
-/

namespace MojoGrimoireTest.Parse.IndexSignatures

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse
open MojoGrimoireTest.Parse.HiddenTypes

private def getter (index result : String) : List String := [
  "@fieldwise_init", "struct U(Copyable):", "    var n: Int",
  s!"    def __getitem__(self, {index}) -> {result}:",
  if result == "Self" || result == "U" then "        return U(1)" else "        return 2"]

private def box (result : String) : List String := [
  "@fieldwise_init", "struct Box(Movable):", s!"    var f: def(List: U) thin -> {result}"]

-- A getter used in another struct's field keeps its own Self, in
-- either declaration order. It never names the enclosing Box.
private def sameGetter := getter "k: Int" "Self"

#guard rejectsIn "Box" (sameGetter ++ box "List[1]") ["pass"] (.valueAsType "List")
#guard rejectsIn "Box" (box "List[1]" ++ sameGetter) ["pass"] (.valueAsType "List")
#guard rejectsIn "Box" (sameGetter ++ box "Array[List[1], 1]") ["pass"] (.valueAsType "List")
#guard rejectsIn "Box" (sameGetter ++ box "List[True]") ["pass"] (.typeMismatch .int .unknown)
#guard rejectsIn "Box" (getter "k: Int" "U" ++ box "List[1]") ["pass"] (.valueAsType "List")

-- A hidden subscript in the method's own result is resolved even
-- when that method is first reached by another declaration.
private def badGetter := getter "List: Int" "List[1]"
private def argument := ["def g(List: U, x: List[1]):", "    pass"]
private def localUse := ["def g(List: U):", "    var x: List[1]"]

#guard rejectsIn "g" (badGetter ++ argument) ["pass"] (.valueAsType "List")
#guard rejectsIn "g" (argument ++ badGetter) ["pass"] (.valueAsType "List")
#guard rejectsIn "g" (localUse ++ badGetter) ["pass"] (.valueAsType "List")
#guard rejectsIn "g" ["def g(List: Int, y: U, x: List[y + 1]):", "    pass",
  "@fieldwise_init", "struct U(Copyable):", "    var n: Int",
  "    def __add__(self, List: Int) -> List[1]:", "        return 2"]
  ["pass"] (.valueAsType "List")

private def badRegister := [
  "@fieldwise_init", "struct U(TrivialRegisterPassable):", "    var xs: List[Int]",
  "    def __getitem__(self, k: Int) -> Int:", "        return 2"]

#guard rejectsIn "g" (localUse ++ badRegister) ["pass"] (.traitConformance "U" trivialTrait)
#guard rejectsIn "g" (argument ++ badRegister) ["pass"] (.traitConformance "U" trivialTrait)
#guard rejectsIn "U" (badRegister ++ localUse) ["pass"] (.traitConformance "U" trivialTrait)

-- Malformed parameter order in the callee appears at the lookup,
-- never during the caller's check of its own written parameter order.
private def malformed := getter "h: def(a: Int, Int) thin -> Int" "Int"
private def bad : Ty := .fn (.cons (some "a") .read .int (.cons none .read .int .nil)) .int false

#guard rejectsIn "g" (["def g(List: U, a: Missing, x: List[1]):", "    pass"] ++ malformed)
  ["pass"] (.unknownVariable "Missing")
#guard rejectsIn "g" (["def g(List: U, x: List[1], a: Missing):", "    pass"] ++ malformed)
  ["pass"] (.invalidType bad)
#guard rejectsIn "g" (argument ++ malformed) ["pass"] (.invalidType bad)
#guard
  let e := CheckError.invalidType bad
  typeNameError { structs := [], funs := [] } (.list (indexErrorType e)) == some e
#guard badParamOrder bad
#guard badParamOrder (.list bad)
#guard badParamOrder (.fn (.cons none .read bad .nil) .int false)
#guard !badParamOrder (indexInvalidType bad)
#guard !validTy { structs := [], funs := [] } (indexInvalidType bad)

-- A field checks the method at the lookup site too, before a
-- conversion of the index and in either declaration order.
#guard ["List[1]", "Array[List[1], 1]", "List[True]"].all fun t =>
  rejectsIn "Box" (box t ++ malformed) ["pass"] (.invalidType bad) &&
  rejectsIn "Box" (malformed ++ box t) ["pass"] (.invalidType bad)

-- A lookup can depend on a declaration whose signature refers to
-- another. Propagate the innermost result through all nine getters.
private def chain (index : String) (reverse : Bool) (e : CheckError) : Bool :=
  let edges := [("A", "B"), ("B", "C"), ("C", "D"), ("D", "E"), ("E", "F"),
    ("F", "G"), ("G", "H"), ("H", "I"), ("I", "Int")]
  let structs := (if reverse then edges.reverse else edges).flatMap fun (s, t) =>
    let k := if s == "I" then index else "1"
    ["@fieldwise_init", s!"struct {s}(Copyable):", "    var n: Int",
     s!"    def __getitem__(self, List: {t}) -> List[{k}]:", "        return 2"]
  rejectsIn "g" (["def g(List: A, x: List[1]):", "    pass"] ++ structs) ["pass"] e

#guard chain "1" false (.valueAsType "List")
#guard chain "1" true (.valueAsType "List")
#guard chain "True" false (.typeMismatch .int .unknown)
#guard chain "True" true (.typeMismatch .int .unknown)
#guard chain "missing" false (.unknownVariable "missing")
#guard chain "missing" true (.unknownVariable "missing")

#guard rejectsIn "g" (argument ++ getter "List: I" "List[1]" ++
  ["@fieldwise_init", "struct I(Copyable):", "    var n: Int"]) ["pass"] (.notAList (.struct "I"))
#guard
  let errors : List CheckError := [.traitConformance "U" trivialTrait, .notAList (.struct "I"),
    .notAList .bool, .notAList .noneType, .missingMethod (.struct "S") "__getitem__"]
  errors.all fun e =>
    typeNameError { structs := [], funs := [] } (.array (indexErrorType e) 1) == some e

-- A resolved dynamic value must not be used as a fresh operand on
-- another pass. A malformed signature keeps its own payload too.
#guard [sameGetter, badGetter, malformed].all fun methods =>
  match parseRaw ("\n".intercalate (box "List[1]" ++ methods ++ ["def main():", "    pass"])) with
  | .error _ => false
  | .ok raw =>
    let prog := markHidden raw
    (resolveCollections prog).structs.flatMap StructDecl.signatureTypes ==
      prog.structs.flatMap StructDecl.signatureTypes

-- Model-only consistency. A disconnected declaration cannot select
-- the error of mutually dependent signatures. No error class is fixed.
private def reciprocal (left right : String) (extra : List String) : Option Ty := do
  let node (s t k : String) := ["@fieldwise_init", s!"struct {s}(Copyable):", "    var n: Int",
     s!"    def __getitem__(self, List: {t}) -> List[{k}]:", "        return 2"]
  let lines := node "A" "B" left ++ node "B" "A" right ++ extra ++ ["def main():", "    pass"]
  let raw ← (parseRaw ("\n".intercalate lines)).toOption
  let a ← (markHidden raw).structs.find? (·.name == "A")
  let getter ← a.methods.find? (·.name == "__getitem__")
  pure getter.result

private def unchanged (a b : String) : Bool :=
  let t := reciprocal a b []
  t == some (.list (.struct a)) &&
    t == reciprocal a b ["@fieldwise_init", "struct C(Copyable):", "    var n: Int"]

#guard unchanged "1" "True"
#guard unchanged "missing" "other"
#guard unchanged "missing" "True"
#guard unchanged "1" "Bool"
#guard reciprocal "Int" "missing" [] == some (.list .int)
#guard reciprocal "Int" "missing" ["@fieldwise_init", "struct C(Copyable):", "    var n: Int"] ==
  some (.list .int)

-- A malformed signature is the error payload at the point where it
-- is used. Even an index in that type must stay exactly as written.
#guard
  let lines := getter "h: def(List: U, Int) thin -> List[1]" "Int"
  match parseRaw ("\n".intercalate (lines ++ ["def main():", "    pass"])) with
  | .error _ => false
  | .ok raw =>
    let parameter (p : Program) : Option Ty := do
      let u ← p.structs.head?
      let fd ← u.methods.head?
      let h ← fd.params[1]?
      pure h.ty
    (parameter raw).any badParamOrder && parameter (markHidden raw) == parameter raw

-- When a pending application contains another application, keep
-- the original operand too. This pins no error for the cycle.
#guard
  let lines := ["@fieldwise_init", "struct U(Copyable):",
    "    var f: def(List: U, Array: Int) thin -> List[Array[1, 1]]",
    "    def __getitem__(self, k: Int) -> Int:", "        return 2",
    "def main():", "    pass"]
  match parseRaw ("\n".intercalate lines) with
  | .error _ => false
  | .ok raw =>
    let fields (p : Program) := p.structs.flatMap (·.fields)
    !(fields raw).isEmpty && fields (markHidden raw) == fields raw

end MojoGrimoireTest.Parse.IndexSignatures
