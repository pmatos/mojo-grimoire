import MojoGrimoire.Check.Instantiate

/-!
Tests of the static checker: small programs, each accepted or rejected with
the expected class of error. Each is written in Mojo in its comment. The
shared declarations are a resource `Res`, whose destructor prints, a
copyable `Pt`, and functions that take a `Res` by each convention.
-/

namespace MojoGrimoireTest.Check

open MojoGrimoire.Core MojoGrimoire.Check

private def v (x : Name) : Place := .var x
private def fld (x f : Name) : Place := .field (.var x) f
private def use (x : Name) : Expr := .place (v x)
private def res : Ty := .struct "Res"

/-- `@fieldwise_init struct Res: var id: Int; def __deinit__(deinit self): print("drop", self.id)` -/
private def resDecl : StructDecl :=
  ⟨"Res", [("id", .int)], .none, true, none,
    some [.print [.str "drop", .place (fld "self" "id")]], [], [], false⟩

/-- `@fieldwise_init struct Pt(Copyable): var x: Int; var y: Int` -/
private def ptDecl : StructDecl := ⟨"Pt", [("x", .int), ("y", .int)], .explicit, true, none, none, [], [], false⟩

/-- `@fieldwise_init struct Pair: var a: Res; var b: Res` -/
private def pairDecl : StructDecl :=
  ⟨"Pair", [("a", res), ("b", res)], .none, true, none, none, [], [], false⟩

/-- `def consume(var r: Res): print(r.id)` -/
private def consume : FunDecl := ⟨"consume", [⟨.owned, "r", res⟩], .noneType,
  [.print [.place (fld "r" "id")]], none⟩

/-- `def show(r: Res): print(r.id)` -/
private def showRes : FunDecl := ⟨"show", [⟨.read, "r", res⟩], .noneType,
  [.print [.place (fld "r" "id")]], none⟩

/-- `def bump(mut r: Res, other: Res): r.id = r.id + other.id` -/
private def bump : FunDecl := ⟨"bump", [⟨.mutable, "r", res⟩, ⟨.read, "other", res⟩], .noneType,
  [.assign (fld "r" "id") (.binary .add (.place (fld "r" "id")) (.place (fld "other" "id")))], none⟩

/-- `def addInts(mut a: Int, b: Int): a = a + b` -/
private def addInts : FunDecl := ⟨"addInts", [⟨.mutable, "a", .int⟩, ⟨.read, "b", .int⟩], .noneType,
  [.assign (v "a") (.binary .add (use "a") (use "b"))], none⟩

/-- `def incBoth(mut a: Int, mut b: Int): a = a + 1` -/
private def incBoth : FunDecl := ⟨"incBoth", [⟨.mutable, "a", .int⟩, ⟨.mutable, "b", .int⟩],
  .noneType, [.assign (v "a") (.binary .add (use "a") (.int 1))], none⟩

/-- `def takeId(var r: Res) -> Int: return r.id` -/
private def takeId : FunDecl :=
  ⟨"takeId", [⟨.owned, "r", res⟩], .int, [.ret (some (.place (fld "r" "id")))], none⟩

private def lib : List FunDecl := [consume, showRes, bump, addInts, incBoth, takeId]

/-- A program with the shared declarations, extra functions `funs`, and a
`main` whose body is `body`. -/
private def prog (body : List Stmt) (funs : List FunDecl := []) (structs : List StructDecl := []) :
    Program :=
  { structs := [resDecl, ptDecl, pairDecl] ++ structs,
    funs := lib ++ funs ++ [⟨"main", [], .noneType, body, none⟩] }

private def newRes (x : Name) (n : Int) : Stmt := .decl x res (some (.call "Res" [.int n]))

/-- The class of error a program is rejected with, or `none` if it is
accepted. -/
private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error
private def boolArg : FunDecl :=
  ⟨"f", [⟨.read, "b", .bool⟩], .noneType, [], none⟩

private def boolPair : FunDecl :=
  ⟨"f", [⟨.read, "a", .bool⟩, ⟨.read, "b", .bool⟩], .noneType, [], none⟩

private def emptyLiteral : Expr := .list .unknown []

private def unknownPlace : Expr := .place (v "zz")

private def uninitializedPlace : Expr := .place (v "b")

#guard verdict (prog [.expr (.call "f" [emptyLiteral])] [boolArg]) ==
  some (.typeMismatch .bool .unknown)
#guard verdict (prog [.expr (.call "f" [unknownPlace, emptyLiteral])] [boolPair]) ==
  some (.unknownVariable "zz")
#guard verdict (prog [.expr (.call "f" [emptyLiteral, unknownPlace])] [boolPair]) ==
  some (.unknownVariable "zz")
#guard verdict (prog [.decl "b" .bool none,
  .expr (.call "f" [uninitializedPlace, emptyLiteral])] [boolPair]) ==
  some (.typeMismatch .bool .unknown)
#guard verdict (prog [.decl "b" .bool none,
  .expr (.call "f" [emptyLiteral, uninitializedPlace])] [boolPair]) ==
  some (.typeMismatch .bool .unknown)

-- Accepted: transfer, borrows, mutation and an explicit copy.
#guard verdict (prog [newRes "a" 1, newRes "b" 2,
  .expr (.call "bump" [use "a", use "b"]), .expr (.call "show" [use "a"]),
  .expr (.call "consume" [.transfer (v "a")]),
  .decl "p" (.struct "Pt") (some (.call "Pt" [.int 1, .int 2])),
  .decl "q" (.struct "Pt") (some (.copy (v "p"))),
  .print [.str "sum", .binary .add (.place (fld "p" "x")) (.place (fld "q" "y"))]]) == none

-- `consume(a^); print(a.id)`: a use after a transfer.
#guard verdict (prog [newRes "a" 1, .expr (.call "consume" [.transfer (v "a")]),
  .print [.place (fld "a" "id")]]) == some (.uninitializedUse (fld "a" "id"))

-- `var b = a` for a `Res`, which is not implicitly copyable.
#guard verdict (prog [newRes "a" 1, .decl "b" res (some (use "a"))]) == some (.implicitCopy res)

-- `consume(a)` copies `a` implicitly into a `var` parameter.
#guard verdict (prog [newRes "a" 1, .expr (.call "consume" [use "a"])]) ==
  some (.implicitCopy res)

-- `a.copy()` of a `Res`, which is not `Copyable`.
#guard verdict (prog [newRes "a" 1, .decl "b" res (some (.copy (v "a")))]) ==
  some (.notCopyable res)

-- `def take(r: Res): consume(r^)`: a transfer out of a `read` parameter.
#guard verdict (prog [] [⟨"take", [⟨.read, "r", res⟩], .noneType,
  [.expr (.call "consume" [.transfer (v "r")])], none⟩]) == some (.transferFromBorrowed (v "r"))

-- `def set(r: Res): r.id = 0`: an assignment through a `read` parameter.
#guard verdict (prog [] [⟨"set", [⟨.read, "r", res⟩], .noneType,
  [.assign (fld "r" "id") (.int 0)], none⟩]) == some (.immutablePlace (fld "r" "id"))

-- `bump(a, a)`: `a` passed `mut` and also as a location.
#guard verdict (prog [newRes "a" 1, .expr (.call "bump" [use "a", use "a"])]) ==
  some (.argumentExclusivity (v "a"))

-- `print(a.id, takeId(a^))` and `print(a.id + takeId(a^))`: a place operand is
-- read once every operand is evaluated, after the move.
#guard verdict (prog [newRes "a" 1,
  .print [.place (fld "a" "id"), .call "takeId" [.transfer (v "a")]]]) ==
  some (.uninitializedUse (fld "a" "id"))
#guard verdict (prog [newRes "a" 1,
  .print [.binary .add (.place (fld "a" "id")) (.call "takeId" [.transfer (v "a")])]]) ==
  some (.uninitializedUse (fld "a" "id"))

-- `incBoth(n, n)`: two `mut` arguments alias, even of type `Int`.
#guard verdict (prog [.decl "n" .int (some (.int 1)),
  .expr (.call "incBoth" [use "n", use "n"])]) == some (.argumentExclusivity (v "n"))

-- `addInts(n, n)` is allowed: an `Int` passed `read` is copied.
#guard verdict (prog [.decl "n" .int (some (.int 1)),
  .expr (.call "addInts" [use "n", use "n"])]) == none

-- `bump(Res(1), a)`: a temporary passed `mut` is a value that may not
-- change, as the compiler reports it (#81).
#guard verdict (prog [newRes "a" 1, .expr (.call "bump" [.call "Res" [.int 1], use "a"])]) ==
  some (.immutablePlace (.var "bump"))

-- `while c: consume(a^)`: a move in a loop of a value from before it, which
-- the next iteration would use uninitialized.
#guard verdict (prog [newRes "a" 1, .decl "c" .bool (some (.bool false)),
  .whileLoop (use "c") [.expr (.call "consume" [.transfer (v "a")])]]) ==
  some (.uninitializedUse (v "a"))

-- The same loop is accepted when the body initializes `a` again.
#guard verdict (prog [newRes "a" 1, .decl "c" .bool (some (.bool false)),
  .whileLoop (use "c") [.expr (.call "consume" [.transfer (v "a")]),
    .assign (v "a") (.call "Res" [.int 2])]]) == none

-- `if c: consume(a^)` then `show(a)`: `a` may have been moved.
#guard verdict (prog [newRes "a" 1, .decl "c" .bool (some (.bool true)),
  .ifElse (use "c") [.expr (.call "consume" [.transfer (v "a")])] [],
  .expr (.call "show" [use "a"])]) == some (.uninitializedUse (v "a"))

-- A branch that returns does not count: `a` is initialized after the `if`.
#guard verdict (prog [newRes "a" 1, .decl "c" .bool (some (.bool true)),
  .ifElse (use "c") [.expr (.call "consume" [.transfer (v "a")]), .ret none] [],
  .expr (.call "show" [use "a"])]) == none

-- Moving a field out of a `Pair` that then ends is not: the compiler cannot
-- destroy it. `Check/PartialMoves.lean` tests the rule in full.
#guard verdict (prog [.decl "p" (.struct "Pair") (some (.call "Pair" [.call "Res" [.int 1],
  .call "Res" [.int 2]])), .expr (.call "consume" [.transfer (fld "p" "a")])]) ==
  some (.partiallyDestroyed "p")

-- Moving the `Res` out of a struct with a `__deinit__` of its own is not.
#guard verdict (prog [.decl "h" (.struct "Holder") (some (.call "Holder" [.call "Res" [.int 1]])),
  .expr (.call "consume" [.transfer (fld "h" "r")])] []
  [⟨"Holder", [("r", res)], .none, true, none, some [.print [.str "holder"]], [], [], false⟩]) ==
  some (.partiallyDestroyed "h")

-- In its own `__deinit__`, a struct may move its fields out.
#guard verdict (prog [] [] [⟨"Holder", [("r", res)], .none, true, none,
  some [.expr (.call "consume" [.transfer (fld "self" "r")])], [], [], false⟩]) == none

-- `__init__` must initialize every field of `self`.
#guard verdict (prog [] [] [⟨"Two", [("x", .int), ("y", .int)], .none, false,
  some ⟨"__init__", [⟨.out, "self", .struct "Two"⟩], .noneType,
    [.assign (fld "self" "x") (.int 1)], none⟩, none, [], [], false⟩]) == some (.uninitializedAtExit "self")

-- It may initialize them one by one.
#guard verdict (prog [.decl "t" (.struct "Two") (some (.call "Two" []))] []
  [⟨"Two", [("x", .int), ("y", .int)], .none, false,
  some ⟨"__init__", [⟨.out, "self", .struct "Two"⟩], .noneType,
    [.assign (fld "self" "x") (.int 1), .assign (fld "self" "y") (.int 2)], none⟩, none, [], [], false⟩]) == none

-- `def f() -> Int: pass`: a function with a result must return.
#guard verdict (prog [] [⟨"f", [], .int, [.pass], none⟩]) == some (.missingReturn "f")

-- `def f() -> Int: return`: a bare `return` gives `None`, which does not have
-- the result type: `typeMismatch` of the result type from `None`, not
-- `invalidReturn`.
#guard verdict (prog [] [⟨"f", [], .int, [.ret none], none⟩]) ==
  some (.typeMismatch .int .noneType)

-- The same for a list result and a struct result.
#guard verdict (prog [] [⟨"g", [], .list .int, [.ret none], none⟩]) ==
  some (.typeMismatch (.list .int) .noneType)
#guard verdict (prog [] [⟨"h", [], res, [.ret none], none⟩]) ==
  some (.typeMismatch res .noneType)

-- Returning an owned local moves it; returning a `read` parameter copies it.
#guard verdict (prog [] [⟨"make", [], res, [newRes "r" 1, .ret (some (use "r"))], none⟩]) == none
#guard verdict (prog [] [⟨"same", [⟨.read, "r", res⟩], res, [.ret (some (use "r"))], none⟩]) ==
  some (.implicitCopy res)

-- Types: `1 + True`, whose `IntLiteral` operand's overloads none fits
-- (#88), `if 1:`, and `print(a)` of a struct, which `print` reads by
-- reference and cannot write.
#guard verdict (prog [.expr (.binary .add (.int 1) (.bool true))]) ==
  some (.noMatchingMethod "__add__")
#guard verdict (prog [.ifElse (.int 1) [] []]) == some (.typeMismatch .bool .int)
#guard verdict (prog [newRes "a" 1, .print [use "a"]]) == some (.notPrintable res)

-- Names: an unknown variable, a duplicate declaration, a declaration that would
-- hide an outer variable, and a name reused by sibling blocks.
#guard verdict (prog [.print [use "nope"]]) == some (.unknownVariable "nope")
#guard verdict (prog [.decl "x" .int (some (.int 1)), .decl "x" .int (some (.int 2))]) ==
  some (.duplicate "x")
#guard verdict (prog [.decl "x" .int (some (.int 1)),
  .ifElse (.bool true) [.decl "x" .bool (some (.bool true))] [], .print [use "x"]]) ==
  some (.duplicate "x")
#guard verdict (prog [.ifElse (.bool true) [.decl "x" .int (some (.int 1))]
  [.decl "x" .bool (some (.bool true))]]) == none

-- A struct that contains itself directly or through an array, and a program
-- without `main`. Through a list it is accepted (D-0006).
#guard verdict (prog [] [] [⟨"Loop", [("next", .struct "Loop")], .none, true, none, none, [], [], false⟩]) ==
  some (.recursiveStruct "Loop")
#guard verdict (prog [] [] [⟨"Loop", [("next", .list (.struct "Loop"))], .none, true, none, none, [], [], false⟩]) ==
  none
#guard verdict (prog [] [] [⟨"Loop", [("next", .array (.struct "Loop") 2)], .none, true, none, none, [], [], false⟩]) ==
  some (.recursiveStruct "Loop")
#guard verdict { structs := [], funs := [] } == some .noMain

/-- `@fieldwise_init struct S: var f₁: t₁; …`, a struct of the fields `fs`. -/
private def fw (n : Name) (fs : List (Name × Ty)) : StructDecl := ⟨n, fs, .none, true, none, none, [], [], false⟩

private def sA : Ty := .struct "A"
private def sB : Ty := .struct "B"
private def sC : Ty := .struct "C"

/-- The verdict on a program with the structs `ss` and an empty `main`. -/
private def cyc (ss : List StructDecl) : Option CheckError := verdict (prog [] [] ss)

-- A cycle of structs with a list edge and a plain edge is accepted, in either
-- order and through a third struct: `A` holds a `List[B]`, `B` holds an `A`.
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("a", sA)]] == none
#guard cyc [fw "B" [("a", sA)], fw "A" [("bs", .list sB)]] == none
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("c", sC)], fw "C" [("a", sA)]] == none
-- A list under an array, or an array under a list, is a list edge; an array
-- edge in a cycle that has both kinds does not matter.
#guard cyc [fw "A" [("bs", .array (.list sB) 1)], fw "B" [("a", sA)]] == none
#guard cyc [fw "A" [("bs", .list (.array sB 1))], fw "B" [("a", sA)]] == none
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("c", sC)], fw "C" [("as", .array sA 1)]] == none
-- A cycle with no plain edge is accepted when it has a list edge, as the
-- fixed compiler accepts it (D-0006): lists alone, a list and an array, and
-- a ring of three lists.
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("as", .list sA)]] == none
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("as", .array sA 1)]] == none
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("cs", .list sC)], fw "C" [("as", .list sA)]] == none
-- A cycle with no list edge is rejected: plain edges, an array and a plain
-- edge, or arrays alone. A cycle of arrays alone is rejected where `A`'s
-- declaration resolves `B`'s, at `B`'s field that leads back to `A` (#358).
#guard cyc [fw "A" [("b", sB)], fw "B" [("a", sA)]] == some (.recursiveStruct "A")
#guard cyc [fw "A" [("bs", .array sB 1)], fw "B" [("a", sA)]] == some (.recursiveStruct "A")
#guard cyc [fw "A" [("bs", .array sB 1)], fw "B" [("as", .array sA 1)]] ==
  some (.recursiveStruct "B")
-- A struct on several cycles, each with a list edge, is accepted.
#guard cyc [fw "A" [("bs", .list sB), ("xs", .list sA)], fw "B" [("a", sA)]] == none
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("a", sA), ("xs", .list sA)]] == none
-- One rejected cycle rejects the struct, though another cycle is accepted; a
-- cycle that does not pass through a struct rejects the structs on it.
#guard cyc [fw "A" [("bs", .list sB), ("a", sA)], fw "B" [("as", .list sA)]] ==
  some (.recursiveStruct "A")
#guard cyc [fw "A" [("bs", .list sB)], fw "B" [("c", sC)], fw "C" [("b", sB)]] ==
  some (.recursiveStruct "B")

-- A struct's declaration is resolved at its place, or from a list or array
-- field of a struct before it (#358). A cycle of arrays is rejected there,
-- before an earlier struct's field that cannot be copied, in either order; a
-- cycle by value, or one through a struct that declares `__deinit__`, after.
private def resR : StructDecl := fw "R" [("id", .int)]
private def bad : StructDecl := ⟨"Bad", [("r", .struct "R")], .explicit, true, none, none, [], [], false⟩
private def twin (t : Ty) : StructDecl := fw "Twin" [("halves", t)]
private def withDeinit (sd : StructDecl) : StructDecl := { sd with deinit := some [] }
private def uncopyable : Option CheckError := some (.uncopyableField "Bad" "r" (.struct "R"))
#guard cyc [resR, bad, twin (.array (.struct "Twin") 2)] == some (.recursiveStruct "Twin")
#guard cyc [twin (.array (.struct "Twin") 2), resR, bad] == some (.recursiveStruct "Twin")
#guard cyc [resR, bad, twin (.array (.array (.struct "Twin") 2) 2)] ==
  some (.recursiveStruct "Twin")
#guard cyc [resR, bad, twin (.struct "Twin")] == uncopyable
#guard cyc [resR, bad, withDeinit (twin (.array (.struct "Twin") 2))] == uncopyable
#guard cyc [resR, bad, fw "A" [("bs", .array sB 1)], fw "B" [("a", sA)]] == uncopyable
#guard cyc [resR, bad, withDeinit (fw "A" [("bs", .array sB 1)]), fw "B" [("as", .array sA 1)]] ==
  uncopyable
-- A method `__del__`, the destructor's older name, counts as one.
#guard cyc [resR, bad, { twin (.array (.struct "Twin") 2) with
  methods := [⟨"__del__", [⟨.deinit, "self", .struct "Twin"⟩], .noneType, [], none⟩] }] ==
  uncopyable
-- Through a field of arrays of arrays, a struct with `__deinit__` resolves `B`,
-- which leads back to it.
#guard cyc [resR, bad, withDeinit (fw "A" [("bs", .array (.array sB 1) 1)]),
  fw "B" [("as", .array sA 1)]] == some (.recursiveStruct "B")
-- `B`, resolved from `A`'s field, reports its duplicate field before `Q`'s
-- type; through a field by value, or from a struct with `__deinit__`, it does not.
private def q : StructDecl := fw "Q" [("x", .struct "Nope")]
private def dupB : StructDecl := fw "B" [("x", .int), ("x", .int)]
#guard cyc [fw "A" [("bs", .array sB 1)], q, dupB] == some (.duplicate "x")
#guard cyc [fw "A" [("bs", .list sB)], q, dupB] == some (.duplicate "x")
#guard cyc [fw "A" [("b", sB)], q, dupB] == some (.invalidType (.struct "Nope"))
#guard cyc [withDeinit (fw "A" [("bs", .array sB 1)]), q, dupB] ==
  some (.invalidType (.struct "Nope"))
-- A field on a cycle with no list is rejected though the resolution reached it
-- through a list. A cycle through a list stays accepted (D-0006), as above.
#guard cyc [resR, bad, fw "A" [("xs", .list sB), ("bs", .array sB 1)],
  fw "B" [("as", .array sA 1)]] == some (.recursiveStruct "B")
#guard cyc [fw "A" [("bs", .array sB 1)], fw "B" [("bs", .list sB)]] == none

/-- The structs `S0`, …, `S(n-1)`, each holding the next in a field of type
`wrap (S(i+1))`, the last holding `last`. -/
private def chain (n : Nat) (wrap : Ty → Ty) (last : Ty) : List StructDecl :=
  (List.range n).map fun i =>
    fw s!"S{i}" [("next", if i + 1 == n then last else wrap (.struct s!"S{i + 1}"))]

-- The search runs to the end of the longest chain: a ring of plain edges
-- through eight structs is rejected, a ring of lists accepted, and so is a
-- chain of plain edges through all of them that ends in an `Int`. A chain
-- that ends in a struct the program lacks is an invalid type.
#guard cyc (chain 8 id (.struct "S0")) == some (.recursiveStruct "S0")
#guard cyc (chain 8 .list (.list (.struct "S0"))) == none
#guard cyc (chain 8 id .int) == none
#guard cyc (chain 8 id (.struct "U")) == some (.invalidType (.struct "U"))

-- A search that runs out of fuel before it has reached every struct gives
-- nothing, which rejects the field, rather than accepting it.
#guard reach (prog [] [] (chain 4 id .int)) (fun _ => true) 2 ["S0"] ["S0"] == none
#guard reach (prog [] [] (chain 4 id .int)) (fun _ => true) 4 ["S0"] ["S0"] ==
  some ["S0", "S1", "S2", "S3"]

-- An inconsistent order cannot hide an unchecked read in main, nor in
-- a struct method, even if main never calls that method (#458).
private def uncheckedRead := [Stmt.decl "x" .int none, .print [use "x"]]
private def missedMain : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, uncheckedRead, none⟩], order := [.func 1] }
#guard verdict missedMain == some (.uninitializedUse (v "x"))
private def missedMethod : Program :=
  { structs := [{ptDecl with methods :=
      [⟨"m", [⟨.read, "self", .struct "Pt"⟩], .noneType, uncheckedRead, none⟩]}],
    funs := [⟨"main", [], .noneType, [], none⟩], order := [.func 0, .struct 0 [.field 0, .field 1]] }
#guard verdict missedMethod == some (.uninitializedUse (v "x"))

end MojoGrimoireTest.Check
