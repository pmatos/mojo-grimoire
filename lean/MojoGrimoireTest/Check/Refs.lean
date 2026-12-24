import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Elaborate

/-!
Tests of references: `ref` bindings and functions that return a reference
with an origin, in the checker and in elaboration. Each is written in Mojo
in its comment. `Res` is a struct with a destructor, and `Box` holds one.
-/

namespace MojoGrimoireTest.Check.Refs

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

private def v (x : Name) : Place := .var x
private def use (x : Name) : Expr := .place (v x)
private def res : Ty := .struct "Res"
private def newRes (x : Name) (n : Int) : Stmt := .decl x res (some (.call "Res" [.int n]))
private def call (f : Name) (args : List Expr) : Stmt := .expr (.call f args)
private def say (s : String) : Stmt := .print [.str s]

/-- `@fieldwise_init struct Res: var id: Int; def __deinit__(deinit self): print(self.id)` -/
private def resDecl : StructDecl :=
  ⟨"Res", [("id", .int)], .none, true, none,
    some [.print [.place (.field (v "self") "id")]], [], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Box: var r: Res; def get(ref self) -> ref [self] Box: return self` -/
private def boxDecl : StructDecl :=
  ⟨"Box", [("r", res)], .none, true, none, none,
    [⟨"get", [⟨.ref, "self", .struct "Box"⟩], .struct "Box",
      [.ret (some (use "self"))], some ["self"], false⟩], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Pair: var items: Array[Int, 2]` -/
private def pairDecl : StructDecl :=
  ⟨"Pair", [("items", .array .int 2)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `def pick(ref a: Res, ref b: Res, first: Bool) -> ref [a, b] Res:
if first: return a else: return b` -/
private def pick : FunDecl :=
  ⟨"pick", [⟨.ref, "a", res⟩, ⟨.ref, "b", res⟩, ⟨.read, "first", .bool⟩], res,
    [.ifElse (use "first") [.ret (some (use "a"))] [.ret (some (use "b"))]], some ["a", "b"], false⟩

/-- `def left(ref a: Res, ref b: Res) -> ref [a] Res: return a` -/
private def left : FunDecl :=
  ⟨"left", [⟨.ref, "a", res⟩, ⟨.ref, "b", res⟩], res, [.ret (some (use "a"))], some ["a"], false⟩

/-- `def look(a: Res) -> ref [a] Res: return a` -/
private def look : FunDecl :=
  ⟨"look", [⟨.read, "a", res⟩], res, [.ret (some (use "a"))], some ["a"], false⟩

/-- `def bigger(ref a: Int, ref b: Int) -> ref [a, b] Int` -/
private def bigger : FunDecl :=
  ⟨"bigger", [⟨.ref, "a", .int⟩, ⟨.ref, "b", .int⟩], .int,
    [.ifElse (.binary .gt (use "a") (use "b")) [.ret (some (use "a"))] [.ret (some (use "b"))]],
    some ["a", "b"], false⟩

private def lib : List FunDecl :=
  [⟨"show", [⟨.read, "r", res⟩], .noneType, [], none, false⟩,
   ⟨"bump", [⟨.mutable, "r", res⟩], .noneType, [], none, false⟩,
   ⟨"consume", [⟨.owned, "r", res⟩], .noneType, [], none, false⟩,
   ⟨"swapRes", [⟨.mutable, "a", res⟩, ⟨.mutable, "b", res⟩], .noneType, [], none, false⟩,
   pick, left, look, bigger]

/-- `def pickInt(ref x: Int) -> ref [x] Int: return x` -/
private def pickInt : FunDecl :=
  ⟨"pickInt", [⟨.ref, "x", .int⟩], .int, [.ret (some (use "x"))], some ["x"], false⟩

/-- `def chooseInt(ref a: Int, ref b: Int) -> ref [a] Int: return a` -/
private def chooseInt : FunDecl :=
  ⟨"chooseInt", [⟨.ref, "a", .int⟩, ⟨.ref, "b", .int⟩], .int,
    [.ret (some (use "a"))], some ["a"], false⟩

/-- `def pick2Int(ref a: Int, ref b: Int, first: Bool) -> ref [a, b] Int` -/
private def pick2Int : FunDecl :=
  ⟨"pick2Int", [⟨.ref, "a", .int⟩, ⟨.ref, "b", .int⟩, ⟨.read, "first", .bool⟩], .int,
    [.ifElse (use "first") [.ret (some (use "a"))] [.ret (some (use "b"))]],
    some ["a", "b"], false⟩

/-- `def idInt(v: Int) -> Int: return v` -/
private def idInt : FunDecl :=
  ⟨"idInt", [⟨.read, "v", .int⟩], .int, [.ret (some (use "v"))], none, false⟩

/-- The program with the extra functions `funs` and a `main` whose body is
`body`. -/
private def prog (body : List Stmt) (funs : List FunDecl := []) : Program :=
  { structs := [resDecl, boxDecl, pairDecl], funs := lib ++ funs ++ [⟨"main", [], .noneType, body, none, false⟩] }

private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error

private def ab : List Stmt := [newRes "a" 1, newRes "b" 2]
private def pickAB : Expr := .call "pick" [use "a", use "b", .bool true]

-- The declarations above are accepted, and so is `ref r = a; show(r)`.
#guard verdict (prog (ab ++ [.refDecl "r" (use "a"), call "show" [use "r"]])) == none

-- `ref r = pick(a, b, True); bump(r)`: both `ref` arguments may be changed.
#guard verdict (prog (ab ++ [.refDecl "r" pickAB, call "bump" [use "r"]])) == none

-- `ref r = a; r = Res(5)` writes through the reference.
#guard verdict (prog (ab ++ [.refDecl "r" (use "a"), .assign (v "r") (.call "Res" [.int 5])])) ==
  none

-- `ref r = look(a); bump(r)`: a reference through a `read` parameter is immutable.
#guard verdict (prog (ab ++ [.refDecl "r" (.call "look" [use "a"]), call "bump" [use "r"]])) ==
  some (.immutablePlace (v "r"))

-- `ref r = a; consume(a^); show(r)`: `a` is gone when `r` is used.
#guard verdict (prog (ab ++ [.refDecl "r" (use "a"), call "consume" [.transfer (v "a")],
  call "show" [use "r"]])) == some (.uninitializedUse (v "a"))

-- Binding after the move is allowed. Only a use before a is replaced
-- reads a missing value (#132).
private def bindAfterMove : List Stmt :=
  [newRes "a" 7, call "consume" [.transfer (v "a")], .refDecl "r" (use "a")]

#guard verdict (prog bindAfterMove) == none
#guard verdict (prog (bindAfterMove ++ [call "show" [use "r"]])) ==
  some (.uninitializedUse (v "a"))
#guard verdict (prog (bindAfterMove ++ [.assign (v "a") (.call "Res" [.int 9]),
  call "show" [use "r"]])) == none

-- `var x: Int; ref r = x; x = 1; print(r)` reads the value assigned after binding.
#guard verdict (prog [.decl "x" .int none, .refDecl "r" (use "x"),
  .assign (v "x") (.int 1), .print [use "r"]]) == none

-- `ref r = a; consume(r^)`: a value cannot be moved out through a reference (#85).
#guard verdict (prog (ab ++ [.refDecl "r" (use "a"), call "consume" [.transfer (v "r")]])) ==
  some (.transferFromElement (v "r"))

-- `ref r = a; swapRes(r, a)`: `r` and `a` are the same location.
#guard verdict (prog (ab ++ [.refDecl "r" (use "a"), call "swapRes" [use "r", use "a"]])) ==
  some (.argumentExclusivity (v "r"))

-- `ref r = Res(1)`: a value is not a location.
#guard verdict (prog [.refDecl "r" (.call "Res" [.int 1])]) == some .notAReference

-- `ref r = pick(Res(1), b, True)`: a temporary origin argument lives as
-- long as the reference, as the compiler keeps it (#80).
#guard verdict (prog (ab ++ [.refDecl "r" (.call "pick" [.call "Res" [.int 1], use "b",
  .bool true])])) == none

-- `var c = pick(a, b, True)`: reading the reference copies a `Res` implicitly.
#guard verdict (prog (ab ++ [.decl "c" res (some pickAB)])) == some (.implicitCopy res)

-- `var n = bigger(i, j)` copies the `Int` it points to.
#guard verdict (prog [.decl "i" .int (some (.int 1)), .decl "j" .int (some (.int 2)),
  .decl "n" .int (some (.call "bigger" [use "i", use "j"])), .print [use "n"]]) == none

-- `def wrong(ref a: Res, ref b: Res) -> ref [a] Res: return b`
#guard verdict (prog [] [⟨"wrong", [⟨.ref, "a", res⟩, ⟨.ref, "b", res⟩], res,
  [.ret (some (use "b"))], some ["a"], false⟩]) == some (.escapingReference "wrong")

-- `def twice(ref y: Int) -> ref [y] Int: return pickInt(1)`: a returned
-- reference to a temporary origin argument is an escaping reference (#366),
-- and the result type is compared first.
#guard verdict (prog [] [pickInt, ⟨"twice", [⟨.ref, "y", .int⟩], .int,
  [.ret (some (.call "pickInt" [.int 1]))], some ["y"], false⟩]) ==
  some (.escapingReference "twice")
#guard verdict (prog [] [pickInt, ⟨"twice", [⟨.ref, "y", .int⟩], .bool,
  [.ret (some (.call "pickInt" [.int 1]))], some ["y"], false⟩]) ==
  some (.typeMismatch .bool .int)

-- The same for a construction, a call's result and an operation.
#guard verdict (prog [] [⟨"twice", [⟨.ref, "y", res⟩], res,
  [.ret (some (.call "look" [.call "Res" [.int 1]]))], some ["y"], false⟩]) ==
  some (.escapingReference "twice")
#guard verdict (prog [] [pickInt, idInt, ⟨"twice", [⟨.ref, "y", .int⟩], .int,
  [.ret (some (.call "pickInt" [.call "idInt" [.int 1]]))], some ["y"], false⟩]) ==
  some (.escapingReference "twice")
#guard verdict (prog [] [pickInt, ⟨"twice", [⟨.ref, "y", .int⟩], .int,
  [.ret (some (.call "pickInt" [.binary .add (.int 1) (.int 2)]))], some ["y"], false⟩]) ==
  some (.escapingReference "twice")

-- One temporary origin argument among several: `return pick2Int(1, y, True)`.
#guard verdict (prog [] [pick2Int, ⟨"twice", [⟨.ref, "y", .int⟩], .int,
  [.ret (some (.call "pick2Int" [.int 1, use "y", .bool true]))], some ["y"], false⟩]) ==
  some (.escapingReference "twice")

-- A temporary passed to a parameter that the origin does not name is left
-- out of the return's origins: `return chooseInt(y, 1)` is accepted.
#guard verdict (prog [] [chooseInt, ⟨"get", [⟨.ref, "y", .int⟩], .int,
  [.ret (some (.call "chooseInt" [use "y", .int 1]))], some ["y"], false⟩]) == none

/-- A function `name(ref b: Box) -> ref [b] Res` whose body is `body`. -/
private def fromBox (name : Name) (body : List Stmt) : FunDecl :=
  ⟨name, [⟨.ref, "b", .struct "Box"⟩], res, body, some ["b"], false⟩

private def br : Place := .field (v "b") "r"

-- `return b.r`: a field of the parameter shares its origin (#1395), as
-- `rejected/return_param_field` records.
#guard verdict (prog [] [fromBox "getR" [.ret (some (.place br))]]) == none

-- `ref r = b.r; return r`, and `return look(b.r)`: the same field, reached
-- through a reference or a call (`rejected/return_field_through_*`).
#guard verdict (prog [] [fromBox "viaRef" [.refDecl "r" (.place br), .ret (some (use "r"))]]) ==
  none
#guard verdict (prog [] [fromBox "viaCall" [.ret (some (.call "look" [.place br]))]]) == none

-- `def first(ref p: Pair) -> ref [p] Int: return p.items[0]`: an element of
-- an array held in a field (`rejected/return_field_array_element`).
#guard verdict (prog [] [⟨"first", [⟨.ref, "p", .struct "Pair"⟩], .int,
  [.ret (some (.place (.index (.field (v "p") "items") (.int 0))))], some ["p"], false⟩]) ==
  none

-- `def corner(ref g: Array[Array[Int, 2], 2]) -> ref [g] Int: return g[1][0]`
#guard verdict (prog [] [⟨"corner", [⟨.ref, "g", .array (.array .int 2) 2⟩], .int,
  [.ret (some (.place (.index (.index (v "g") (.int 1)) (.int 0))))], some ["g"], false⟩]) == none

-- `struct Box: def get(ref self) -> ref [self] Res: return self.r`
#guard
  let get : FunDecl := ⟨"get", [⟨.ref, "self", .struct "Box"⟩], res,
    [.ret (some (.place (.field (v "self") "r")))], some ["self"], false⟩
  verdict { structs := [resDecl, { boxDecl with methods := [get] }],
            funs := [⟨"main", [], .noneType, [], none, false⟩] } == none

-- `def owned(var a: Res) -> ref [a] Res`: the reference names the
-- argument's place, which the call consumes (#888).
#guard verdict (prog [] [⟨"owned", [⟨.owned, "a", res⟩], res,
  [.ret (some (use "a"))], some ["a"], false⟩]) == none

-- `def ownedInt(var a: Int) -> ref [a] Int`: a `var` `Int` has no
-- memory origin (#888).
#guard verdict (prog [] [⟨"ownedInt", [⟨.owned, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["a"], false⟩]) == some (.escapingReference "ownedInt")

-- `def sr(a: Int) -> ref [a] Int`: a `read` `Int` or `Bool` has no memory
-- origin (#225). A `mut` one cannot lend its origin either. A `ref` one can.
#guard verdict (prog [] [⟨"sr", [⟨.read, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["a"], false⟩]) == some (.escapingReference "sr")
#guard verdict (prog [] [⟨"sr", [⟨.read, "a", .bool⟩], .bool,
  [.ret (some (use "a"))], some ["a"], false⟩]) == some (.escapingReference "sr")
#guard verdict (prog [] [⟨"sr", [⟨.ref, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["a"], false⟩]) == none

#guard verdict (prog [] [⟨"sr", [⟨.mutable, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["a"], false⟩]) == some (.escapingReference "sr")
#guard verdict (prog [] [⟨"sr", [⟨.mutable, "a", .bool⟩], .bool,
  [.ret (some (use "a"))], some ["a"], false⟩]) == some (.escapingReference "sr")

-- A thin function has the same restriction on its origin (#418, #225).
private def functionOrigin (c : Conv) : Option CheckError :=
  let ty := Ty.fn (.cons none .read .int .nil) .int false
  verdict (prog [] [⟨"sr", [⟨c, "a", ty⟩], ty, [.ret (some (use "a"))], some ["a"], false⟩])

#guard functionOrigin .read == some (.escapingReference "sr")
#guard functionOrigin .mutable == some (.escapingReference "sr")
#guard functionOrigin .owned == some (.escapingReference "sr")
#guard functionOrigin .ref == none

-- `struct P(Copyable, RegisterPassable)`, `def sr(a: P) -> ref [a] P`.
-- The restriction on an explicit RegisterPassable applies after the last
-- name, even for a read. A ref argument supplies its own origin.
private def registerResult (conv : Conv) (os : List OriginPart := ["a"]) : Option CheckError :=
  let ty := Ty.struct "P"
  let sd : StructDecl := ⟨"P", [("n", .int)], .explicit, true, none, none, [], [], false,
    ["Copyable", "RegisterPassable"], false, [], false, [], []⟩
  let fd : FunDecl := ⟨"sr", [⟨conv, "a", ty⟩], ty, [.ret (some (use "a"))], some os, false⟩
  verdict { (prog [] [fd]) with structs := sd :: (prog []).structs }

#guard registerResult .read == some (.escapingReference "sr")
#guard registerResult .mutable == some (.escapingReference "sr")
#guard registerResult .owned == some (.escapingReference "sr")
#guard registerResult .ref == none
-- A missing name wins here. Its class remains on #440.
#guard registerResult .read ["a", "missing"] == some (.invalidOrigin "sr")
#guard registerResult .mutable ["a", "missing"] == some (.invalidOrigin "sr")
#guard registerResult .owned ["a", "missing"] == some (.invalidOrigin "sr")

-- A read of an Int fails before a later missing name.
#guard verdict (prog [] [⟨"sr", [⟨.read, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["a", "missing"], false⟩]) == some (.escapingReference "sr")

-- `def sr(var b: Int, a: Int) -> ref [b, a] Int`: the compiler finds the
-- `read` `Int` before the `var` parameter, and before a `None` result.
#guard verdict (prog [] [⟨"sr", [⟨.owned, "b", .int⟩, ⟨.read, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["b", "a"], false⟩]) == some (.escapingReference "sr")
#guard verdict (prog [] [⟨"sr", [⟨.read, "a", .int⟩], .noneType,
  [.ret none], some ["a"], false⟩]) == some (.escapingReference "sr")

-- `def sr(a: Int) -> ref [a] Int`, then `def g(a: Int, a: Int)`: the
-- compiler resolves `g` after `sr`, unless a body before `sr` calls it
-- (#231).
#guard verdict (prog [] [⟨"sr", [⟨.read, "a", .int⟩], .int, [.ret (some (use "a"))], some ["a"], false⟩,
  ⟨"g", [⟨.read, "a", .int⟩, ⟨.read, "a", .int⟩], .noneType, [], none, false⟩]) == some (.escapingReference "sr")
#guard verdict (prog [] [⟨"h", [], .noneType, [call "g" [.int 1, .int 2]], none, false⟩,
  ⟨"sr", [⟨.read, "a", .int⟩], .int, [.ret (some (use "a"))], some ["a"], false⟩,
  ⟨"g", [⟨.read, "a", .int⟩, ⟨.read, "a", .int⟩], .noneType, [], none, false⟩]) == some (.duplicate "a")

-- `def sr(a: Int) -> ref [b, a] Int`: a name it does not know comes first.
-- The compiler reports it as `unknownVariable`, the model as `invalidOrigin`.
#guard verdict (prog [] [⟨"sr", [⟨.read, "a", .int⟩], .int,
  [.ret (some (use "a"))], some ["b", "a"], false⟩]) == some (.invalidOrigin "sr")

/-- The body of `main` once elaborated. -/
private def elabMain (body : List Stmt) : List Stmt :=
  (elabFun (prog body) ⟨"main", [], .noneType, body, none, false⟩).body

-- `ref r = pick(a, b, True); print("x"); show(r)`: `a` and `b` live until the
-- last use of `r`.
#guard elabMain (ab ++ [.refDecl "r" pickAB, say "x", call "show" [use "r"]]) ==
  ab ++ [.refDecl "r" pickAB, say "x", call "show" [use "r"], .drop (v "b"), .drop (v "a")]

-- `ref r = left(a, b)`: only `a` is in the origin, so `b` dies at once.
#guard
  let lr := Expr.call "left" [use "a", use "b"]
  elabMain (ab ++ [.refDecl "r" lr, say "x", call "show" [use "r"]]) ==
    ab ++ [.refDecl "r" lr, .drop (v "b"), say "x", call "show" [use "r"], .drop (v "a")]

-- `var bx = Box(Res(1)); ref r = bx.get(); print("x"); show(r.r)`: the box
-- lives as long as the reference into it.
#guard
  let bx := Stmt.decl "bx" (.struct "Box") (some (.call "Box" [.call "Res" [.int 1]]))
  let get := Stmt.refDecl "r" (.method (v "bx") "get" [])
  let showR := call "show" [.place (.field (v "r") "r")]
  elabMain [bx, get, say "x", showR] == [bx, get, say "x", showR, .drop (v "bx")]

end MojoGrimoireTest.Check.Refs
