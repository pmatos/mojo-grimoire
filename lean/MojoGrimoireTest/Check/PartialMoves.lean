import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Elab.Elaborate

/-!
Tests of the checker on fields moved out of a struct with `^`. Each program
is written in Mojo in its comment. A field moved from a whole owner
must be restored before that owner ends or is overwritten. In Mojo, `p^` of type `Int` or `Bool` is the place `p`, which
inference rewrites it to, as `Parse/TrivialTransfer.lean` tests.

The shared declarations are a resource `Res`, whose destructor prints, a
`Pair` of two of them, a `Box` that holds a `Pair` and an `Int`, a copyable
`Pt` of two `Int`s, and functions that take a `Res`.
-/

namespace MojoGrimoireTest.Check.PartialMoves

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

private def v (x : Name) : Place := .var x
private def fld (x f : Name) : Place := .field (.var x) f
private def fld2 (x f g : Name) : Place := .field (.field (.var x) f) g
private def res : Ty := .struct "Res"
private def pair : Ty := .struct "Pair"
private def newRes (n : Int) : Expr := .call "Res" [.int n]
private def newPair (a b : Int) : Expr := .call "Pair" [newRes a, newRes b]

/-- `@fieldwise_init struct Res: var id: Int; def __deinit__(deinit self): print("drop", self.id)` -/
private def resDecl : StructDecl :=
  ⟨"Res", [("id", .int)], .none, true, none,
    some [.print [.str "drop", .place (fld "self" "id")]], [], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Pair: var a: Res; var b: Res` -/
private def pairDecl : StructDecl := ⟨"Pair", [("a", res), ("b", res)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Box: var p: Pair; var n: Int` -/
private def boxDecl : StructDecl :=
  ⟨"Box", [("p", pair), ("n", .int)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Pt(Copyable): var x: Int; var y: Int` -/
private def ptDecl : StructDecl := ⟨"Pt", [("x", .int), ("y", .int)], .explicit, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `def consume(var r: Res): print(r.id)` -/
private def consume : FunDecl := ⟨"consume", [⟨.owned, "r", res⟩], .noneType,
  [.print [.place (fld "r" "id")]], none, false⟩

/-- `def show(r: Res): print(r.id)` -/
private def showRes : FunDecl := ⟨"show", [⟨.read, "r", res⟩], .noneType,
  [.print [.place (fld "r" "id")]], none, false⟩

/-- A program with the shared declarations, extra functions `funs` and
structs `structs`, and a `main` whose body is `body`. -/
private def prog (body : List Stmt) (funs : List FunDecl := []) (structs : List StructDecl := []) :
    Program :=
  { structs := [resDecl, pairDecl, boxDecl, ptDecl] ++ structs,
    funs := [consume, showRes] ++ funs ++ [⟨"main", [], .noneType, body, none, false⟩] }

/-- The class of error a program is rejected with, or `none` if it is
accepted. -/
private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error

private def declPair (x : Name) : Stmt := .decl x pair (some (newPair 1 2))
private def moveOut (p : Place) : Stmt := .expr (.call "consume" [.transfer p])

-- `consume(p.a^)` and `p` ends: its field `a` is still moved out.
#guard verdict (prog [declPair "p", moveOut (fld "p" "a")]) == some (.partiallyDestroyed "p")

-- `consume(p.a^); show(p.b)`: using the other field does not end `p`.
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"), .expr (.call "show" [.place (fld "p" "b")])]) ==
  some (.partiallyDestroyed "p")

-- `consume(p.a^); show(p.b); p.a = Res(3)`: the field is assigned again before
-- `p` ends, so using `p.b` in between is allowed.
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"),
  .expr (.call "show" [.place (fld "p" "b")]), .assign (fld "p" "a") (newRes 3)]) == none

-- Moving every field out still leaves `p` with fields moved out.
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"), moveOut (fld "p" "b")]) ==
  some (.partiallyDestroyed "p")
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"), moveOut (fld "p" "b"),
  .assign (fld "p" "a") (newRes 3), .assign (fld "p" "b") (newRes 4)]) == none

-- `consume(p.a^); p = Pair(...)`: the assignment destroys the old value of `p`,
-- which has a field moved out.
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"), .assign (v "p") (newPair 3 4)]) ==
  some (.partiallyDestroyed "p")

-- A field moved out of a nested struct: `b.p` may not be overwritten, nor may
-- `b` end, until `b.p.a` is assigned again.
#guard verdict (prog [.decl "b" (.struct "Box") (some (.call "Box" [newPair 1 2, .int 3])),
  moveOut (fld2 "b" "p" "a"), .assign (fld "b" "p") (newPair 3 4)]) == some (.partiallyDestroyed "b")
#guard verdict (prog [.decl "b" (.struct "Box") (some (.call "Box" [newPair 1 2, .int 3])),
  moveOut (fld2 "b" "p" "a"), .print [.place (fld "b" "n")],
  .assign (fld2 "b" "p" "a") (newRes 3)]) == none

-- `var q = b.p^; b.p.a = Res(3); b.p.b = Res(4)`: assigning each field of the
-- moved part does not count as assigning the part again.
#guard verdict (prog [.decl "b" (.struct "Box") (some (.call "Box" [newPair 1 2, .int 3])),
  .decl "q" pair (some (.transfer (fld "b" "p"))),
  .assign (fld2 "b" "p" "a") (newRes 3), .assign (fld2 "b" "p" "b") (newRes 4)]) ==
  some (.partiallyDestroyed "b")

-- After `var q = b.p^`, a field added to the empty part and moved
-- away again leaves nothing to destroy at `b.p = Pair(...)` (#145).
private def replacePair (body : List Stmt) : Program :=
  prog ([.decl "b" (.struct "Box") (some (.call "Box" [newPair 1 2, .int 3]))] ++
    body ++ [.assign (fld "b" "p") (newPair 8 9)])

private def takePair : Stmt := .decl "q" pair (some (.transfer (fld "b" "p")))
private def fillA : Stmt := .assign (fld2 "b" "p" "a") (newRes 5)
private def takeA : Stmt := moveOut (fld2 "b" "p" "a")
private def takeB : Stmt := moveOut (fld2 "b" "p" "b")

#guard verdict (replacePair [takePair, fillA, takeA]) == none
#guard verdict (elabProgram (replacePair [takePair, fillA, takeA])) == none
#guard verdict (replacePair [takePair, fillA, .assign (fld2 "b" "p" "b") (newRes 6), takeA, takeB]) == none
#guard verdict (replacePair [takePair, fillA, takeA, fillA, takeA]) == none

-- Changing the old pair before moving it whole does not affect a later
-- refill. Changing the inside of that refill does.
private def priorEdits := replacePair [.assign (fld "b" "p") (newPair 3 4), fillA, takePair, fillA, takeA]
#guard verdict priorEdits == none
#guard verdict (elabProgram priorEdits) == none
#guard verdict (replacePair [takePair, fillA, .assign (.field (fld2 "b" "p" "a") "id") (.int 6), takeA]) ==
  some (.partiallyDestroyed "b")
#guard verdict (replacePair [takePair, fillA, fillA, takeA]) == some (.partiallyDestroyed "b")
#guard verdict (replacePair [takePair, fillA]) == some (.partiallyDestroyed "b")

-- Both fields taken from a whole pair still prevent replacement, even
-- when the other branch took the pair whole.
#guard verdict (replacePair [takeA, takeB]) == some (.partiallyDestroyed "b")
-- A runtime test keeps both edges. A literal keeps just the selected edge (#265).
private def replaceBranch (other : List Stmt) := replacePair [
  .decl "flag" .bool (some (.bool true)),
  .ifElse (.place (v "flag")) [takePair, fillA, takeA] other]

#guard verdict (replaceBranch [takeA, takeB]) == some (.partiallyDestroyed "b")
#guard verdict (replaceBranch [takePair]) == none
#guard verdict (replacePair [.ifElse (.bool true) [takePair, fillA, takeA] [takeA, takeB]]) == none
#guard verdict (replacePair [.ifElse (.bool false) [takePair, fillA, takeA] [takeA, takeB]]) ==
  some (.partiallyDestroyed "b")
#guard verdict (replacePair [.ifElse (.bool true) [takePair, fillA, takeA] [takePair]]) == none

-- `consume(p.a^); p.a.id = 3; show(p.a)`: a field refilled one sub-field at a
-- time is not whole again, so it may not be read whole, nor moved out again.
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"), .assign (fld2 "p" "a" "id") (.int 3),
  .expr (.call "show" [.place (fld "p" "a")]), .assign (fld "p" "a") (newRes 4)]) ==
  some (.uninitializedUse (fld "p" "a"))
#guard verdict (prog [declPair "p", moveOut (fld "p" "a"), .assign (fld2 "p" "a" "id") (.int 3),
  moveOut (fld "p" "a"), .assign (fld "p" "a") (newRes 4)]) ==
  some (.uninitializedUse (fld "p" "a"))

-- `ref r = p; consume(p.a^); r = Pair(...)`: overwriting `p` through a
-- reference needs it whole.
#guard verdict (prog [declPair "p", .refDecl "r" (.place (v "p")), moveOut (fld "p" "a"),
  .assign (v "r") (newPair 3 4), .assign (fld "p" "a") (newRes 5)]) ==
  some (.uninitializedUse (v "p"))

-- After an `if`, the field is moved out unless both branches assign it again.
#guard verdict (prog [declPair "p", .decl "c" .bool (some (.bool true)), moveOut (fld "p" "a"),
  .ifElse (.place (v "c")) [.assign (fld "p" "a") (newRes 3)] []]) == some (.partiallyDestroyed "p")
#guard verdict (prog [declPair "p", .decl "c" .bool (some (.bool true)), moveOut (fld "p" "a"),
  .ifElse (.place (v "c")) [.assign (fld "p" "a") (newRes 3)] [.assign (fld "p" "a") (newRes 4)]]) ==
  none

-- A move in an inner block, with `p` used after the block.
#guard verdict (prog [declPair "p", .ifElse (.bool true) [moveOut (fld "p" "a")] [],
  .expr (.call "show" [.place (fld "p" "b")])]) == some (.partiallyDestroyed "p")

-- A loop that moves the field out and assigns it again.
#guard verdict (prog [declPair "p", .decl "c" .bool (some (.bool false)),
  .whileLoop (.place (v "c")) [moveOut (fld "p" "a"), .assign (fld "p" "a") (newRes 3)]]) == none

-- A loop body that refills the field one sub-field at a time leaves it moved
-- out for the next iteration.
#guard verdict (prog [declPair "p", .decl "c" .bool (some (.bool false)),
  .whileLoop (.place (v "c")) [moveOut (fld "p" "a"), .assign (fld2 "p" "a" "id") (.int 3)],
  .assign (fld "p" "a") (newRes 4)]) == some (.uninitializedUse (fld "p" "a"))

-- `def f(var p: Pair): consume(p.a^)`: an owned parameter ends like a local.
#guard verdict (prog [] [⟨"f", [⟨.owned, "p", pair⟩], .noneType, [moveOut (fld "p" "a")], none, false⟩]) ==
  some (.partiallyDestroyed "p")

-- `def f(mut p: Pair): var r = p.a^; show(p.b); p.a = r^`.
#guard verdict (prog [] [⟨"f", [⟨.mutable, "p", pair⟩], .noneType,
  [.decl "r" res (some (.transfer (fld "p" "a"))), .expr (.call "show" [.place (fld "p" "b")]),
   .assign (fld "p" "a") (.transfer (v "r"))], none, false⟩]) == none

-- In `__init__`, a field of the complete `self` may be moved out and assigned again.
#guard verdict (prog [] [] [⟨"Two", [("a", res), ("b", res)], .none, false,
  some ⟨"__init__", [⟨.out, "self", .struct "Two"⟩], .noneType,
    [.assign (fld "self" "a") (newRes 1), .assign (fld "self" "b") (newRes 2),
     .decl "r" res (some (.transfer (fld "self" "a"))),
     .expr (.call "show" [.place (fld "self" "b")]),
     .assign (fld "self" "a") (.transfer (v "r"))], none, false⟩, none, [], [], false, [], false, [], false, [], []⟩]) == none

-- In `__deinit__`, a field of `self` may stay moved out, but not a field of a field.
#guard verdict (prog [] [] [⟨"Holder", [("p", pair), ("r", res)], .none, true, none,
  some [moveOut (fld "self" "r")], [], [], false, [], false, [], false, [], []⟩]) == none
#guard verdict (prog [] [] [⟨"Holder", [("p", pair), ("r", res)], .none, true, none,
  some [moveOut (fld2 "self" "p" "a")], [], [], false, [], false, [], false, [], []⟩]) == some (.partiallyDestroyed "self")

-- Elaboration's drops do not count as fields moved out: it drops whole
-- variables, and the fields of `self` in `__deinit__` one by one.
#guard verdict (elabProgram (prog [declPair "p", moveOut (fld "p" "a"),
  .expr (.call "show" [.place (fld "p" "b")]), .assign (fld "p" "a") (newRes 3)])) == none
#guard verdict (elabProgram (prog [] [] [⟨"Holder", [("p", pair), ("r", res)], .none, true, none,
  some [moveOut (fld "self" "r")], [], [], false, [], false, [], false, [], []⟩])) == none

-- A destructor may leave self.r moved or replace it whole. Rebuilding the
-- resource through its only subfield cannot restore the consumed value.
private def deinitRecheck (tail : List Stmt) : Option CheckError × Option CheckError :=
  let body := moveOut (fld "self" "r") :: tail
  let p := prog [] [] [⟨"Holder", [("p", pair), ("r", res)], .none, true, none, some body, [], [], false, [], false, [], false, [], []⟩]
  let actual := match checkElaborated ⟨elabProgram p⟩ with
    | .ok () => none
    | .error r => some r.error
  (verdict p, actual)

#guard deinitRecheck [] == (none, none)
#guard deinitRecheck [.assign (fld "self" "r") (newRes 2)] == (none, none)
#guard deinitRecheck [.assign (fld2 "self" "r" "id") (.int 2)] ==
  (some (.partiallyDestroyed "self"), some (.partiallyDestroyed "self"))

-- Destruction of a struct built by fields requires all its fields, even
-- though the source checker cannot transfer that struct as a whole value.
private def builtPair := [Stmt.decl "p" pair none,
  .assign (fld "p" "a") (newRes 1), .assign (fld "p" "b") (newRes 2)]

#guard verdict (prog builtPair) == none
#guard verdict (elabProgram (prog builtPair)) == none
#guard verdict (prog (builtPair ++ [.drop (v "p")])) == none
#guard verdict (prog (builtPair ++ [.drop (v "p"), .drop (v "p")])) ==
  some (.uninitializedUse (v "p"))
#guard verdict (prog ((builtPair.take 2) ++ [.drop (v "p")])) ==
  some (.uninitializedUse (v "p"))
#guard verdict (prog (builtPair ++ [.decl "q" pair (some (.transfer (v "p")))])) ==
  some (.uninitializedUse (v "p"))

end MojoGrimoireTest.Check.PartialMoves
