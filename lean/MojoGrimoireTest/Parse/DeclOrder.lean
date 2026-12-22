import MojoGrimoire.Parse.Subset

/-!
Tests of the order of declarations that the parser records (#96): the
functions and structs of a program, and the members of each struct, as
they stand in the source.
-/

namespace MojoGrimoireTest.Parse

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The order of the declarations of the program whose lines are `ls`, as
parsed and inferred, or none for a syntax error. -/
private def orderOf (ls : List String) : Option (List Decl) :=
  match parse ("\n".intercalate ls) with
  | .ok prog => some prog.order
  | .error _ => none

private def mixed : List String := [
  "def f():",
  "    pass",
  "",
  "@fieldwise_init",
  "struct S(Copyable):",
  "    var x: Int",
  "    def m(self) -> Int:",
  "        return self.x",
  "    def __deinit__(deinit self):",
  "        pass",
  "    var y: Int",
  "    def n(self):",
  "        pass",
  "",
  "struct T:",
  "    var z: Int",
  "    def __init__(out self):",
  "        self.z = 0",
  "",
  "def main():",
  "    f()"]

-- Functions and structs interleave in the order of the file, and each
-- struct's members keep theirs.
#guard orderOf mixed == some [.func 0,
  .struct 0 [.field 0, .method 0, .deinit, .field 1, .method 1],
  .struct 1 [.field 0, .init], .func 1]

-- Every initializer stands where the first one does, the last one written
-- after the others, which are methods. Only the last destructor survives.
-- Their positions still make a complete order for all later passes.
private def replaced := [
  "struct U:",
  "    var a: Int",
  "    def __init__(out self):",
  "        self.a = 0",
  "    def __deinit__(deinit self):",
  "        pass",
  "    def m(self):",
  "        pass",
  "    def __init__(out self, a: Int):",
  "        self.a = a",
  "    def __deinit__(deinit self):",
  "        pass",
  "",
  "def main():",
  "    pass"]
#guard orderOf replaced == some [.struct 0 [.field 0, .method 1, .init, .method 0, .deinit], .func 0]
#guard (parse ("\n".intercalate replaced)).toOption.any fun p => p.declOrder == p.order

-- `parseSubset` keeps the order too.
#guard (match parseSubset ("\n".intercalate mixed) with
  | .ok prog => prog.order.length == 4
  | .error _ => false)

-- A program built by hand records no order, and `declOrder` falls back to
-- its structs, then its functions.
private def counter : StructDecl :=
  ⟨"C", [("a", .int), ("b", .int)], .none, false, some ⟨"__init__", [], .noneType, [], none, false⟩,
    some [], [⟨"m", [], .noneType, [], none, false⟩], [], false, [], false, [], false, [], []⟩

#guard ({ structs := [counter], funs := [⟨"f", [], .noneType, [], none, false⟩, ⟨"main", [], .noneType, [], none, false⟩] } :
    Program).declOrder ==
  [.struct 0 [.field 0, .field 1, .init, .deinit, .method 0], .func 0, .func 1]

-- A parsed program gives its own order.
#guard (match parse ("\n".intercalate mixed) with
  | .ok prog => prog.declOrder == prog.order && !prog.order.isEmpty
  | .error _ => false)

-- A complete order can give either group of declarations or members in
-- any order, including a hand-written permutation of their indices.
private def twoFuns : List FunDecl :=
  [⟨"f", [], .noneType, [], none, false⟩, ⟨"main", [], .noneType, [], none, false⟩]
private def full : Program := { structs := [counter], funs := twoFuns }
private def reverseOrder : List Decl :=
  [.func 1, .struct 0 [.method 0, .field 1, .deinit, .init, .field 0], .func 0]
#guard ({ full with order := reverseOrder }).declOrder == reverseOrder

private def emptyStruct : StructDecl := ⟨"Empty", [], .none, false, none, none, [], [], false, [], false, [], false, [], []⟩
private def interleaved : List Decl := [.struct 1 [], .func 1,
  .struct 0 [.method 0, .init, .field 1, .field 0, .deinit], .func 0]
#guard ({ full with structs := [counter, emptyStruct], order := interleaved }).declOrder == interleaved

-- A bad declaration or member makes the *whole* order use the default,
-- including the other declarations whose order was otherwise usable.
#guard [[Decl.func 0, .func 0, .struct 0 counter.defaultMembers],
    [.func 1, .func 0], [.func 1, .struct 1 counter.defaultMembers, .func 0],
    [.func 1, .struct 0 counter.defaultMembers, .func 2]].all fun order =>
  ({ full with order }).declOrder == full.declOrder
#guard [[], [.field 0, .field 0, .init, .deinit, .method 0],
    [.field 0, .field 2, .init, .deinit, .method 0],
    [.field 0, .field 1, .init, .init, .method 0],
    [.field 0, .field 1, .init, .deinit],
    [.field 0, .field 1, .init, .deinit, .method 1]].all fun members =>
  ({ full with order := [.func 1, .struct 0 members, .func 0] }).declOrder == full.declOrder
private def bare : Program := {full with structs := [{counter with init := none, deinit := none}]}
#guard [Member.init, .deinit].all fun extra =>
  ({ bare with order := [.func 1, .struct 0 [.field 1, .field 0, extra, .method 0], .func 0] }).declOrder ==
    bare.declOrder

end MojoGrimoireTest.Parse
