import MojoGrimoire.Interp.Run

/-!
Tests of the interpreter: small programs, run to the lines they print and
how they end. Each is written in Mojo in its comment. `Res` prints when it
is destroyed, which shows where elaboration put each destruction.
-/

namespace MojoGrimoireTest.Interp

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

private def v (x : Name) : Place := .var x
private def fld (x f : Name) : Place := .field (.var x) f
private def use (x : Name) : Expr := .place (v x)
private def res : Ty := .struct "Res"
private def newRes (x : Name) (n : Int) : Stmt := .decl x res (some (.call "Res" [.int n]))
private def call (f : Name) (args : List Expr) : Stmt := .expr (.call f args)
private def say (s : String) : Stmt := .print [.str s]

/-- `@fieldwise_init struct Res: var id: Int;
def __deinit__(deinit self): print("drop", self.id)` -/
private def resDecl : StructDecl :=
  ⟨"Res", [("id", .int)], .none, true, none,
    some [.print [.str "drop", .place (fld "self" "id")]], [], [], false, [], false, [], false, [], []⟩

/-- `@fieldwise_init struct Pair: var a: Res; var b: Res`, with the
destructor body `deinit` when it is given. -/
private def pairDecl (deinit : Option (List Stmt)) : StructDecl :=
  ⟨"Pair", [("a", res), ("b", res)], .none, true, none, deinit, [], [], false, [], false, [], false, [], []⟩

/-- `struct Counter: var count: Int; def __init__(out self, start: Int):
self.count = start; def get(self) -> Int: return self.count` -/
private def counterDecl : StructDecl :=
  ⟨"Counter", [("count", .int)], .explicit, false,
    some ⟨"__init__", [⟨.out, "self", .struct "Counter"⟩, ⟨.read, "start", .int⟩], .noneType,
      [.assign (fld "self" "count") (use "start")], none, false⟩, none,
    [⟨"get", [⟨.read, "self", .struct "Counter"⟩], .int,
      [.ret (some (.place (fld "self" "count")))], none, false⟩], [], false, [], false, [], false, [], []⟩

private def lib : List FunDecl :=
  [⟨"show", [⟨.read, "r", res⟩], .noneType, [.print [.place (fld "r" "id")]], none, false⟩,
   ⟨"consume", [⟨.owned, "r", res⟩], .noneType,
     [.print [.str "consumed", .place (fld "r" "id")]], none, false⟩,
   ⟨"bump", [⟨.mutable, "r", res⟩], .noneType,
     [.assign (fld "r" "id") (.binary .add (.place (fld "r" "id")) (.int 10))], none, false⟩,
   ⟨"make", [⟨.read, "n", .int⟩], res, [newRes "r" 0,
     .assign (fld "r" "id") (use "n"), .ret (some (.transfer (v "r")))], none, false⟩,
   ⟨"pick", [⟨.ref, "a", res⟩, ⟨.ref, "b", res⟩, ⟨.read, "first", .bool⟩], res,
     [.ifElse (use "first") [.ret (some (use "a"))] [.ret (some (use "b"))]], some ["a", "b"], false⟩,
   ⟨"bumpGet", [⟨.mutable, "r", res⟩], .int,
     [.assign (fld "r" "id") (.binary .add (.place (fld "r" "id")) (.int 10)),
      .ret (some (.int 0))], none, false⟩,
   ⟨"two", [⟨.read, "x", .int⟩, ⟨.read, "y", .int⟩], .noneType,
     [.print [use "x", use "y"]], none, false⟩,
   ⟨"echo", [⟨.read, "k", .int⟩], .int, [.print [use "k"], .ret (some (use "k"))], none, false⟩,
   ⟨"rd", [⟨.read, "r", res⟩], .int, [.ret (some (.int 0))], none, false⟩]

/-- Runs a program whose `main` has the body `body`, where `Pair` has the
destructor body `pairDeinit`, if one is given. -/
private def go (body : List Stmt) (pairDeinit : Option (List Stmt) := none)
    (fuel : Nat := 10000) : Outcome :=
  run { structs := [resDecl, pairDecl pairDeinit, counterDecl],
        funs := lib ++ [⟨"main", [], .noneType, body, none, false⟩] } fuel

/-- `var xs = [1, 2]; xs[echo(i)] = echo(7); print(xs[0], xs[1])`. -/
private def echoAt (i : Int) : Outcome :=
  let xs := v "xs"
  go [.decl "xs" (.list .int) (some (.list (.list .int) [.int 1, .int 2])),
    .assign (.index xs (.call "echo" [.int i])) (.call "echo" [.int 7]),
    .print [.place (.index xs (.int 0)), .place (.index xs (.int 1))]]

-- The index of an assigned element is evaluated before the value (#205).
#guard echoAt 1 == .finished ["1", "7", "1 7"]

-- A value whose last use is the assigned element's index dies there, before
-- the value is evaluated (#306).
#guard go [newRes "d" 1,
    .decl "xs" (.list .int) (some (.list (.list .int) [.int 1, .int 2])),
    .assign (.index (v "xs") (.call "rd" [use "d"])) (.call "echo" [.int 7]),
    .print [.place (.index (v "xs") (.int 0))]] == .finished ["drop 1", "7", "7"]

-- A value whose last use is the assigned value still dies with the value.
#guard go [newRes "d" 1,
    .decl "xs" (.list .int) (some (.list (.list .int) [.int 1, .int 2])),
    .assign (.index (v "xs") (.call "echo" [.int 0])) (.call "rd" [use "d"]),
    .print [.place (.index (v "xs") (.int 0))]] == .finished ["0", "drop 1", "0"]

-- An index out of bounds stops the run before the value is evaluated.
#guard echoAt 5 == .failed .indexOutOfBounds ["5"]

-- `print("hi", 1 + 2, True, 7 // -2, -7 % 3)`
#guard go [.print [.str "hi", .binary .add (.int 1) (.int 2), .bool true,
  .binary .floorDiv (.int 7) (.int (-2)), .binary .mod (.int (-7)) (.int 3)]] ==
  .finished ["hi 3 True -4 2"]

-- `var a = Res(1); var b = Res(2); print("x"); show(a); print("y")`: `b` is
-- never used and dies at once; `a` dies after its last use.
#guard go [newRes "a" 1, newRes "b" 2, say "x", call "show" [use "a"], say "y"] ==
  .finished ["drop 2", "x", "1", "drop 1", "y"]

-- `consume(a^)`: the callee owns `a` and destroys it.
#guard go [newRes "a" 1, call "consume" [.transfer (v "a")], say "end"] ==
  .finished ["consumed 1", "drop 1", "end"]

-- `bump(a); show(a)`: a `mut` argument is changed in place.
#guard go [newRes "a" 1, call "bump" [use "a"], call "show" [use "a"]] ==
  .finished ["11", "drop 11"]

-- `show(Res(4))`: a temporary passed to a borrowing parameter dies after the call.
#guard go [call "show" [.call "Res" [.int 4]], say "end"] == .finished ["4", "drop 4", "end"]

-- `var r = make(5); show(r)`: the returned value is moved out of the callee.
#guard go [.decl "r" res (some (.call "make" [.int 5])), call "show" [use "r"]] ==
  .finished ["5", "drop 5"]

-- `var p = Pair(Res(1), Res(2)); print("x")`: a struct without a destructor
-- has its fields destroyed in order.
#guard go [.decl "p" (.struct "Pair") (some (.call "Pair" [.call "Res" [.int 1],
  .call "Res" [.int 2]])), say "x"] == .finished ["drop 1", "drop 2", "x"]

-- The same with `def __deinit__(deinit self): show(self.b); print("pair")`:
-- `self.a` dies before the body, `self.b` after its last use.
#guard go [.decl "p" (.struct "Pair") (some (.call "Pair" [.call "Res" [.int 1],
  .call "Res" [.int 2]])), say "x"]
  (some [call "show" [.place (fld "self" "b")], say "pair"]) ==
  .finished ["drop 1", "2", "drop 2", "pair", "x"]

-- `var c = Counter(3); print(c.get())`: `__init__` initializes `out self`.
#guard go [.decl "c" (.struct "Counter") (some (.call "Counter" [.int 3])),
  .print [.method (v "c") "get" []]] == .finished ["3"]

-- `var i = 0; var s = 0; while i < 4: s = s + i; i = i + 1; print(s)`
#guard go [.decl "i" .int (some (.int 0)), .decl "s" .int (some (.int 0)),
  .whileLoop (.binary .lt (use "i") (.int 4))
    [.assign (v "s") (.binary .add (use "s") (use "i")),
     .assign (v "i") (.binary .add (use "i") (.int 1))],
  .print [use "s"]] == .finished ["6"]

-- `var xs: List[Int] = [1, 2]; xs.append(3); xs[0] = 9;
-- print(len(xs), xs[len(xs) - 1], xs[0])`
#guard go [.decl "xs" (.list .int) (some (.list (.list .int) [.int 1, .int 2])),
  .expr (.method (v "xs") "append" [.int 3]),
  .assign (.index (v "xs") (.int 0)) (.int 9),
  .print [.call "len" [use "xs"],
    .place (.index (v "xs") (.binary .sub (.call "len" [use "xs"]) (.int 1))),
    .place (.index (v "xs") (.int 0))]] == .finished ["3 3 9"]

-- `var i = -1; print(xs[i])`: a negative index known only at run time is out
-- of bounds.
#guard go [.decl "xs" (.list .int) (some (.list (.list .int) [.int 1])),
  .decl "i" .int (some (.int (-1))), say "x",
  .print [.place (.index (v "xs") (use "i"))]] == .failed .indexOutOfBounds ["x"]

-- `print(xs[5])` stops the run.
#guard go [.decl "xs" (.list .int) (some (.list (.list .int) [.int 1])), say "x",
  .print [.place (.index (v "xs") (.int 5))]] == .failed .indexOutOfBounds ["x"]

-- `var rs = [Res(1), Res(2)]; print("x")`: a list destroys its elements in order.
#guard go [.decl "rs" (.list res) (some (.list (.list res) [.call "Res" [.int 1], .call "Res" [.int 2]])),
  say "x"] == .finished ["drop 1", "drop 2", "x"]

-- `ref r = pick(a, b, False); bump(r); print("x"); show(b)`: `r` points into `b`,
-- and both values live until its last use.
#guard go [newRes "a" 1, newRes "b" 2,
  .refDecl "r" (.call "pick" [use "a", use "b", .bool false]),
  call "bump" [use "r"], say "x", call "show" [use "r"]] ==
  .finished ["x", "12", "drop 12", "drop 1"]

-- `two(a.id, bumpGet(a)); print(a.id + bumpGet(a), a.id)`: an operand that is
-- a place is read once every operand has been evaluated, so it sees the
-- change that a later operand makes.
#guard go [newRes "a" 1,
  call "two" [.place (fld "a" "id"), .call "bumpGet" [use "a"]],
  .print [.binary .add (.place (fld "a" "id")) (.call "bumpGet" [use "a"]),
    .place (fld "a" "id")]] == .finished ["11 0", "21 21", "drop 21"]

-- `print(9223372036854775807 + 1)`: `Int` wraps around.
#guard go [.print [.binary .add (.int 9223372036854775807) (.int 1)]] ==
  .finished ["-9223372036854775808"]

-- `print(1 // 0, -7 % 0)`: a zero divisor gives 0.
#guard go [.print [.binary .floorDiv (.int 1) (.int 0), .binary .mod (.int (-7)) (.int 0)]] ==
  .finished ["0 0"]

-- `while True: pass` runs out of fuel.
#guard go [.whileLoop (.bool true) [.pass]] (fuel := 100) == .failed .outOfFuel []

-- `consume(a^); show(a)` is rejected before it runs.
#guard go [newRes "a" 1, call "consume" [.transfer (v "a")], call "show" [use "a"]] ==
  .rejected ⟨"main", .uninitializedUse (v "a")⟩

/-- How destroying the value `w` stops, with `Pair` and `Res` declared:
`none` when it finishes. -/
private def destroyStop (w : Value) : Option RunError :=
  let prog : Program := { structs := [resDecl, pairDecl none], funs := [] }
  match ((destroy prog 100 w).run ⟨#[], #[], 100, Thunk.mk fun _ => [], none, [], none, {}, {}⟩).1 with
  | .error (.error e) => some e
  | _ => none

-- Unchecked destruction distinguishes an absent value from a partial one (D-0003).
#guard destroyStop .uninit == some (.stuck "destroying an uninitialized value")
#guard destroyStop (.struct "Pair" [("a", .uninit), ("b", .uninit)]) ==
  some (.stuck "destroying an uninitialized value")
#guard destroyStop (.struct "Pair" [("a", .struct "Res" [("id", .int 1)]),
  ("b", .struct "Res" [("id", .int 2)])]) == none
#guard destroyStop (.struct "Pair" [("a", .struct "Res" [("id", .int 1)]), ("b", .uninit)]) ==
  some (.stuck "destroying a partly built Pair")

/-- Execute core terms directly, including ones the checker would reject. -/
private def unchecked (body : List Stmt) : Outcome :=
  runMain { structs := [resDecl], funs := [⟨"main", [], .noneType, body, none, false⟩] } 1000

private def badRead := RunError.stuck "reading an uninitialized or destroyed value"

#guard unchecked [.decl "x" .int none, .decl "y" .int (some (use "x"))] == .failed badRead []
#guard unchecked [newRes "x" 1, .decl "y" res (some (.transfer (v "x"))),
  .decl "z" res (some (.transfer (v "x")))] == .failed badRead []
#guard unchecked [say "before", .decl "x" .int none, .print [use "x"]] == .failed badRead ["before"]
#guard unchecked [newRes "x" 1, .refDecl "r" (.place (fld "x" "id")), .drop (v "x"),
  .print [use "r"]] == .failed badRead ["drop 1"]
#guard unchecked [newRes "x" 1, .drop (v "x"), .drop (v "x")] ==
  .failed (.stuck "destroying an uninitialized value") ["drop 1"]

-- An alias into a list keeps its element path even when the owner loses its list.
#guard unchecked [.decl "xs" (.list .int) (some (.list (.list .int) [.int 1])),
  .refDecl "r" (.place (.index (v "xs") (.int 0))), .drop (v "xs"), .print [use "r"]] ==
  .failed badRead []

-- A stale alias cannot bring its owner back by writing through it. The
-- caller may still initialize the same owned slot directly.
#guard unchecked [newRes "x" 1, .refDecl "r" (use "x"), .drop (v "x"),
  .assign (v "r") (.call "Res" [.int 2])] == .failed badRead ["drop 1"]
#guard unchecked [newRes "x" 1, .drop (v "x"), .assign (v "x") (.call "Res" [.int 2])] ==
  .finished ["drop 1", "drop 2"]

-- Raw core without lifetime extension can return a reference to a temporary
-- that the caller has already destroyed. The reference sees the emptied slot.
private def escapeTemp : Program :=
  let same : FunDecl := ⟨"same", [⟨.ref, "x", res⟩], res, [.ret (some (use "x"))], some ["x"], false⟩
  let body := [Stmt.refDecl "r" (.call "same" [.call "Res" [.int 1]]),
    .print [.place (fld "r" "id")]]
  { structs := [resDecl], funs := [same, ⟨"main", [], .noneType, body, none, false⟩] }

#guard runMain escapeTemp 1000 == .failed badRead ["drop 1"]
#guard run escapeTemp 1000 == .finished ["1", "drop 1"]

-- Conditional cleanup handles an absent slot; a partly built struct still cannot die.
#guard unchecked [newRes "x" 1, .drop (v "x"), .dropIfPresent (v "x")] ==
  .finished ["drop 1"]
#guard go [.decl "p" (.struct "Pair") none, .assign (fld "p" "a") (.call "Res" [.int 1]),
  .dropIfPresent (v "p")] == .rejected ⟨"main", .partiallyDestroyed "p"⟩

-- A conditional move leaves scope cleanup to destroy the value on the path that owns it.
private def conditionalMove (move : Bool) : Outcome :=
  go [newRes "x" 1, .ifElse (.bool move) [call "consume" [.transfer (v "x")]] [],
    say "end"]

#guard conditionalMove true == .finished ["consumed 1", "drop 1", "end"]
#guard conditionalMove false == .finished ["drop 1", "end"]

-- Consuming a subfield may empty the entire owner. A consuming index operand
-- has already destroyed its receiver before the surrounding list is read.
private def takingRes : StructDecl :=
  { resDecl with methods := [⟨"popid", [⟨.owned, "self", res⟩], .int,
    [.ret (some (.place (fld "self" "id")))], none, false⟩] }

private def popid (p : Place) : Expr := .method (.transferred p) "popid" []

#guard run { structs := [takingRes, pairDecl none], funs := [⟨"main", [], .noneType,
  [.decl "p" (.struct "Pair") none, .assign (fld "p" "a") (.call "Res" [.int 1]),
   .print [popid (fld "p" "a")], newRes "i" 1,
   .decl "xs" (.list .int) (some (.list (.list .int) [.int 1, .int 2])),
   .print [.listInit .int [.call "range" [.place (.index (v "xs") (popid (v "i")))]]]],
  none, false⟩] } 1000 == .finished ["drop 1", "1", "drop 1", "[0, 1]"]

-- An integer operand reads the indexed element after its index has consumed
-- the only initialized field of its owner.
#guard run { structs := [takingRes, pairDecl none], funs := [⟨"main", [], .noneType,
  [.decl "p" (.struct "Pair") none, .assign (fld "p" "a") (.call "Res" [.int 1]),
   .decl "xs" (.list .int) (some (.list (.list .int) [.int 4, .int 5])),
   .decl "result" .int (some (.binary .add (.place (.index (v "xs") (popid (fld "p" "a")))) (.int 1))),
   .print [use "result"]], none, false⟩] } 1000 == .finished ["drop 1", "6"]

-- An integer setter loads its index after the right side. The reference
-- may select either a named temporary or the local changed by the RHS.
private def lateIntSetter (first : Bool) : Outcome :=
  let pick : FunDecl := ⟨"pick", [⟨.ref, "a", .int⟩, ⟨.ref, "b", .int⟩, ⟨.read, "first", .bool⟩],
    .int, [.ifElse (use "first") [.ret (some (use "a"))] [], .ret (some (use "b"))], some ["a", "b"], false⟩
  let zero : FunDecl := ⟨"zero", [⟨.mutable, "i", .int⟩], .int,
    [.assign (v "i") (.int 0), .ret (some (.int 17))], none, false⟩
  let i := Expr.call "pick" [.int 0, use "i", .bool first]
  run { structs := [], funs := [pick, zero, ⟨"main", [], .noneType,
    [.decl "x" .int (some (.int 1)), .decl "i" .int (some (.int 1)),
     .assign (.index (v "x") i) (.call "zero" [use "i"]), .print [use "x"]], none, false⟩] } 1000

#guard lateIntSetter false == .finished ["17"]
#guard lateIntSetter true == .finished ["17"]

-- A bare place read as the assigned index is released before the right
-- side, and the setter still reads the element the index selected.
private def placeIndexAssign : Outcome :=
  go [.decl "xs" (.list .int) (some (.list (.list .int) [.int 1, .int 2])),
    newRes "d" 1, .assign (.index (v "xs") (.place (fld "d" "id"))) (.call "echo" [.int 7]),
    .print [.place (.index (v "xs") (.int 0))]]

#guard placeIndexAssign == .finished ["drop 1", "7", "1"]

-- When an index skips the consuming method, its receiver still dies
-- before the next operand is evaluated. On the other path the method
-- has already destroyed the receiver.
private def shortIndex (k : Int) : Outcome :=
  let idx := Expr.binary .or (use "k") (popid (v "r"))
  let left := Expr.binary .add (.place (.index (v "xs") idx)) (.int 1)
  let side : FunDecl := ⟨"side", [], .int, [say "side", .ret (some (.int 0))], none, false⟩
  run { structs := [takingRes], funs := [side, ⟨"main", [], .noneType,
    [.decl "k" .int (some (.int k)), newRes "r" 0, .decl "xs" (.list .int) (some (.list (.list .int) [.int 4, .int 5])),
     .decl "result" .int (some (.binary .add left (.call "side" []))), .print [use "result"]],
    none, false⟩] } 1000

#guard shortIndex 1 == .finished ["drop 0", "side", "6"]
#guard shortIndex 0 == .finished ["drop 0", "side", "5"]

-- An index inside another index still releases its temporary before the
-- outer operand is read and printed.
private def nestedIndex : Program :=
  let same : FunDecl := ⟨"same", [⟨.ref, "x", res⟩], res, [.ret (some (use "x"))], some ["x"], false⟩
  let pos : FunDecl := ⟨"pos", [⟨.ref, "x", res⟩], .int, [.ret (some (.place (fld "x" "id")))], none, false⟩
  let i := Expr.call "pos" [.call "same" [.call "Res" [.int 0]]]
  { structs := [{ resDecl with copying := .implicit }], funs := [same, pos, ⟨"main", [], .noneType,
    [.decl "xs" (.list .int) (some (.list (.list .int) [.int 4, .int 5])),
     .decl "ys" (.list .int) (some (.list (.list .int) [.int 1])),
     .print [.place (.index (v "xs") (.place (.index (v "ys") i)))]], none, false⟩] }

#guard run nestedIndex 1000 == .finished ["drop 0", "5"]

end MojoGrimoireTest.Interp
