import MojoGrimoire.Check.Instantiate

/-!
Tests of a `ref` binding to a place with no memory origin: a parameter of a
type that Mojo uses by value (`byValueIn`), passed `read`, a method's `read
self` of such a type, and a field of either. The compiler rejects each with
"value of type 'T' doesn't have a memory origin in 'ref' binding"
(`escapingReference`), once it has typed the place and, in a `return`,
compared its type with the result type (#569). A `mut`, `ref` or `var`
parameter, a local variable, and a `read` parameter of a type that is used
by location have a memory origin, and their bindings stay accepted. Each
program here is written in Mojo in its comment. The pinned compiler's
results are recorded in `tests/conformance/refs/ref_binding_*` and
`tests/conformance/order/decl_ref_*`.
-/

namespace MojoGrimoireTest.Check.RefByValue

open MojoGrimoire.Core MojoGrimoire.Check

private def v (x : Name) : Place := .var x

/-- `@fieldwise_init struct R(TrivialRegisterPassable): var x: Int` -/
private def trivial : StructDecl :=
  ⟨"R", [("x", .int)], .implicit, true, none, none, [], [], true, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Q(TrivialRegisterPassable): var r: R` -/
private def nested : StructDecl :=
  ⟨"Q", [("r", .struct "R")], .implicit, true, none, none, [], [], true, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct P(Copyable): var y: Int` -/
private def plain : StructDecl :=
  ⟨"P", [("y", .int)], .explicit, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct R(TrivialRegisterPassable): var x: Int; def show(self):
ref c = self; print(c.x)` -/
private def readSelf : StructDecl :=
  ⟨"R", [("x", .int)], .implicit, true, none, none,
    [⟨"show", [⟨.read, "self", .struct "R"⟩], .noneType,
      [.refDecl "c" (.place (v "self")), .print [.place (.field (v "c") "x")]], none, false⟩], [], true, [], false, [], false, [], []⟩

/-- The program of the structs `ss` and the functions `fs`, with a `main`
that takes nothing and returns nothing. -/
private def prog (ss : List StructDecl) (fs : List FunDecl) : Program :=
  { structs := ss, funs := fs ++ [⟨"main", [], .noneType, [], none, false⟩] }

/-- The rejection of the program of the structs `ss` and the functions
`fs`, or `none` when it is accepted. -/
private def verdict (ss : List StructDecl) (fs : List FunDecl) : Option CheckError :=
  match checkProgram (prog ss fs) with
  | .ok () => none
  | .error r => some r.error

-- `def show(a: Int): ref c = a; print(c)`: `a` is a copy, with no memory origin.
#guard verdict [] [⟨"show", [⟨.read, "a", .int⟩], .noneType,
  [.refDecl "c" (.place (v "a")), .print [.place (v "c")]], none, false⟩] ==
  some (.escapingReference "show")

-- `def show(a: R): ref c = a; print(c.x)`: so is a `TrivialRegisterPassable` parameter.
#guard verdict [trivial] [⟨"show", [⟨.read, "a", .struct "R"⟩], .noneType,
  [.refDecl "c" (.place (v "a")), .print [.place (.field (v "c") "x")]], none, false⟩] ==
  some (.escapingReference "show")

-- `def show(a: R): ref c = a.x; print(c)`: a field of one has no memory origin either.
#guard verdict [trivial] [⟨"show", [⟨.read, "a", .struct "R"⟩], .noneType,
  [.refDecl "c" (.place (.field (v "a") "x")), .print [.place (v "c")]], none, false⟩] ==
  some (.escapingReference "show")

-- `def show(a: Q): ref c = a.r.x; print(c)`: at any depth.
#guard verdict [trivial, nested] [⟨"show", [⟨.read, "a", .struct "Q"⟩], .noneType,
  [.refDecl "c" (.place (.field (.field (v "a") "r") "x")), .print [.place (v "c")]], none, false⟩] ==
  some (.escapingReference "show")

-- `def show(self): ref c = self; print(c.x)`: a `read self` of such a type.
#guard verdict [readSelf] [] == some (.escapingReference "show")

-- `def show(self): ref c = self.x; print(c)`: a field of a `read self`.
#guard verdict [⟨"R", [("x", .int)], .implicit, true, none, none,
  [⟨"show", [⟨.read, "self", .struct "R"⟩], .noneType,
    [.refDecl "c" (.place (.field (v "self") "x")), .print [.place (v "c")]], none, false⟩], [], true, [], false, [], false, [], []⟩] [] ==
  some (.escapingReference "show")

-- `def show(p: P): ref c = p.y; print(c)`: `P` is used by location, so `p.y` is a place.
#guard verdict [plain] [⟨"show", [⟨.read, "p", .struct "P"⟩], .noneType,
  [.refDecl "c" (.place (.field (v "p") "y")), .print [.place (v "c")]], none, false⟩] == none

-- A local variable, a `mut` parameter and a `read` list have memory origins.
#guard verdict [] [⟨"local", [], .noneType,
  [.decl "x" .int (some (.int 1)), .refDecl "c" (.place (v "x")), .print [.place (v "c")]], none, false⟩] ==
  none
#guard verdict [] [⟨"take", [⟨.mutable, "a", .int⟩], .noneType,
  [.refDecl "c" (.place (v "a")), .print [.place (v "c")]], none, false⟩] == none
#guard verdict [] [⟨"look", [⟨.read, "xs", .list .int⟩], .noneType,
  [.refDecl "c" (.place (v "xs")), .print [.call "len" [.place (v "c")]]], none, false⟩] == none

-- A duplicated name comes before the place's lack of a memory origin.
#guard verdict [] [⟨"dup", [⟨.read, "a", .int⟩], .noneType,
  [.decl "c" .int (some (.int 1)), .refDecl "c" (.place (v "a")), .print [.place (v "c")]], none, false⟩] ==
  some (.duplicate "c")

-- Typing the place comes before its lack of a memory origin.
#guard verdict [trivial] [⟨"untyped", [⟨.read, "a", .struct "R"⟩], .noneType,
  [.refDecl "c" (.place (.field (v "a") "nope")), .print [.place (v "c")]], none, false⟩] ==
  some (.unknownAttribute "R" "nope")

-- A type error in a `return` comes before the memory origin, as the compiler reports it.
#guard verdict [] [⟨"mismatch", [⟨.read, "a", .int⟩, ⟨.read, "b", .list .int⟩], .bool,
  [.ret (some (.place (v "a")))], some ["b"], false⟩] == some (.typeMismatch .bool .int)

-- `return a` through a `ref` origin: the identical class, from the memory origin.
#guard verdict [] [⟨"out", [⟨.read, "a", .int⟩, ⟨.ref, "b", .int⟩], .int,
  [.ret (some (.place (v "a")))], some ["b"], false⟩] == some (.escapingReference "out")

end MojoGrimoireTest.Check.RefByValue
