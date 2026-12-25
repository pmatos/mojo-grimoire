import MojoGrimoireProofs.Soundness.Ended.Run
import MojoGrimoire.Check.Program
import MojoGrimoire.Elab.Program

/-! The check that every end meets a value and no read follows an end: the
elaboration of a program passes it, and one end too many or too early does not.
A program that passes prints what it prints without its ends. -/

namespace MojoGrimoireTest.Soundness.EndedValues

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Soundness

private def x : Expr := .place (.var "x")
private def y : Expr := .place (.var "y")

/-- `def bump(mut x: Int, y: Int) -> Int: …`, which returns early. -/
private def bump : FunDecl :=
  ⟨"bump", [⟨.mutable, "x", .int⟩, ⟨.read, "y", .int⟩], .int,
    [.ifElse (.binary .lt y (.int 0)) [.ret (some y)] [], .assign (.var "x") (.binary .add x y), .ret (some (.binary .mul x y))],
    none, false⟩

private def programOf (body : List Stmt) : Program :=
  { structs := [], funs := [bump, ⟨"main", [], .noneType, body, none, false⟩], order := [] }

/-- Whether `p` passes the check. -/
private def passes (p : Program) : Bool := Ended.program p

/-- A loop that passes a variable `mut` and reads it after. -/
private def counting : Program := programOf
  [.decl "x" .int (some (.int 1)), .decl "y" .int none, .assign (.var "y") (.int 2),
    .whileLoop (.binary .lt x (.int 9)) [.print [.call "bump" [x, y], x]],
    .ifElse (.binary .and (.binary .gt x y) (.bool true)) [.expr (.call "bump" [y, .unary .neg x])] [.pass], .print [y]]

/-- What the run of an explicit program prints and that of the program without its ends. -/
private def prints (p : Program) : Outcome × Outcome := (runMain p 200, runMain (stripProgram p) 200)

#guard (checkProgram counting).isOk
#guard passes (elabProgram counting)
#guard
  let printed := Outcome.finished ["6 3", "10 5", "14 7", "18 9", "2"]
  prints (elabProgram counting) == (printed, printed)

/-- The expression `e` with the ends `ps` after it. -/
private def ended (e : Expr) (ps : List Place) : Expr := if ps.isEmpty then e else .withDrops e [] [] ps

/-- A program that prints `x + x`, the first `x` with the ends `a`, the second with `b` and both with `c`. -/
private def twice (a b c : List Place) : Program := programOf
  [.decl "x" .int (some (.int 1)), .print [ended (.binary .add (ended x a) (ended x b)) c]]

/-- Whether the run of `p` is stuck. -/
private def stuck (p : Program) : Bool := runMain p 200 matches .failed (.stuck _) _

#guard passes (twice [] [] [])
#guard passes (twice [] [] [.var "x"])
-- An end before the second read, and one with it, while the first operand still waits to be read.
#guard !passes (twice [.var "x"] [] []) && stuck (twice [.var "x"] [] [])
#guard !passes (twice [] [.var "x"] []) && stuck (twice [] [.var "x"] [])
-- The same end twice.
#guard !passes (twice [] [.var "x"] [.var "x"]) && stuck (twice [] [.var "x"] [.var "x"])

/-! # Assignments -/

/-- A variable that is assigned itself, and one that a call changes before its result replaces it. -/
private def assigned : Program := programOf
  [.decl "x" .int (some (.int 1)), .assign (.var "x") x, .assign (.var "x") (.call "bump" [x, .int 2]), .print [x]]

/-- `x = bump(x, 2)` with the ends `a` of the arguments and the ends `b` around all of it. -/
private def replaced (a b : List Place) : Program := programOf
  [.decl "x" .int (some (.int 1)), .assign (.var "x") (.withDrops (.withDrops (.call "bump" [x, .int 2]) [] [] a) b [] []), .print [x]]

#guard (checkProgram assigned).isOk
#guard passes (elabProgram assigned)
#guard
  let printed := Outcome.finished ["6"]
  prints (elabProgram assigned) == (printed, printed)
#guard passes (replaced [] [.var "x"])
#guard !passes (replaced [] [.var "x", .var "x"]) && stuck (replaced [] [.var "x", .var "x"])
#guard !passes (replaced [.var "x"] [.var "x"]) && stuck (replaced [.var "x"] [.var "x"])

-- A loop that ends a variable in each of its rounds, and a read of a variable that has no value yet.
#guard !passes (programOf [.decl "x" .int (some (.int 1)), .whileLoop (.bool true) [.drop (.var "x")]])
#guard !passes (programOf [.decl "x" .int none, .print [x]])

/-! # Values that no variable takes -/

/-- A program that gives `e` to a variable that nothing reads. -/
private def unused (e : Expr) : Program := programOf
  [.decl "x" .int (some (.int 1)), .decl "y" .int (some e), .print [x]]

/-- Whether the elaborated `main` of `p` has a result that dies as its call ends. -/
private def unreads (p : Program) : Bool := (findFun p "main").any (·.body.any fun st => (st.unmade?).any (·.2.1 matches .expr _))

#guard (checkProgram (unused (.call "bump" [x, .int 2]))).isOk
#guard unreads (elabProgram (unused (.call "bump" [x, .int 2])))
#guard passes (elabProgram (unused (.call "bump" [x, .int 2])))
#guard
  let printed := Outcome.finished ["3"]
  prints (elabProgram (unused (.call "bump" [x, .int 2]))) == (printed, printed)
-- The call ends the variable that it changed, which is printed after; a place is no result of a call.
#guard
  let p := unused (unreadOf (.var "y") (ended (.call "bump" [x, .int 2]) [.var "x"]))
  !passes p && stuck p
#guard passes (unused (unmadeOf (.var "y") x)) && !passes (unused (unreadOf (.var "y") x))

/-! # Lists -/

private def xs : Expr := .place (.var "xs")
private def at' (i : Expr) : Expr := .place (.index (.var "xs") i)
private def ints (ks : List Int) : Expr := .list (.list .int) (ks.map .int)
private def append (e : Expr) : Stmt := .expr (.method (.var "xs") "append" [e])
private def pop (args : List Expr) : Expr := .method (.var "xs") "pop" args

/-- A list that grows, shrinks and changes in a loop. -/
private def growing : Program := programOf
  [.decl "xs" (.list .int) (some (ints [3, 1])), .decl "x" .int (some (.int 0)),
    .whileLoop (.binary .lt x (.int 3)) [append (.binary .mul x (at' (.int 0))), .assign (.var "x") (.binary .add x (.int 1))],
    .decl "y" .int (some (pop [])), .assign (.index (.var "xs") (.int 1)) (.binary .add y (.call "len" [xs])), .print [at' (.int 1), .call "len" [xs]],
    .print [pop [.int 0]]]

#guard (checkProgram growing).isOk
#guard passes (elabProgram growing)
#guard
  let printed := Outcome.finished ["10 4", "3"]
  prints (elabProgram growing) == (printed, printed)

/-- An element that is read once the operand after it has made the list shorter: both runs stop alike.
The checker refuses it, the check of the ends does not. -/
private def shorter : Program := programOf
  [.decl "xs" (.list .int) (some (ints [3, 1])), .print [at' (.int 1), pop []]]

#guard passes shorter
#guard
  let stops := Outcome.failed .indexOutOfBounds []
  prints shorter == (stops, stops)

/-- A program that prints an element of `xs` with the ends `a` around it, and then the length of `xs`. -/
private def after (a : List Place) : Program := programOf
  [.decl "xs" (.list .int) (some (ints [3, 1])), .print [ended (at' (.int 1)) a], .print [.call "len" [xs]]]

#guard passes (after [])
-- The list ends while its length still waits to be read.
#guard !passes (after [.var "xs"]) && stuck (after [.var "xs"])

/-! # Structs -/

private def fieldwise (s : Name) (fields : List (Name × Ty)) : StructDecl :=
  { name := s, fields, copying := .none, fieldwiseInit := true, init := none, deinit := none, methods := [] }

/-- `def area(b: Box) -> Int: return b.size.w * b.size.h + b.edge`. -/
private def area : FunDecl :=
  let part (fs : List Name) : Expr := .place (fs.foldl .field (.var "b"))
  ⟨"area", [⟨.read, "b", .struct "Box"⟩], .int,
    [.ret (some (.binary .add (.binary .mul (part ["size", "w"]) (part ["size", "h"])) (part ["edge"])))], none, false⟩

/-- A program with the structs `Size` and `Box`, which holds a `Size`, and the function `area`. -/
private def withStructs (body : List Stmt) : Program :=
  { structs := [fieldwise "Size" [("w", .int), ("h", .int)], fieldwise "Box" [("size", .struct "Size"), ("edge", .int)]],
    funs := [area, ⟨"main", [], .noneType, body, none, false⟩],
    order := [.struct 0 [.field 0, .field 1], .struct 1 [.field 0, .field 1], .func 0, .func 1] }

/-- The area of a new box whose operands are `w`, `h` and `edge`. -/
private def areaOf (w h edge : Expr) : Expr := .call "area" [.call "Box" [.call "Size" [w, h], edge]]

/-- Boxes made of variables, one of which is read for the last time in the second. -/
private def boxes : Program := withStructs
  [.decl "x" .int (some (.int 2)), .print [areaOf x (.int 3) x], .decl "y" .int (some (areaOf x x (.int 1))), .print [y]]

#guard (checkProgram boxes).isOk
#guard passes (elabProgram boxes)
#guard
  let printed := Outcome.finished ["8", "5"]
  prints (elabProgram boxes) == (printed, printed)

/-- The area of a box with two operands `x`, the first with the ends `a`, the second with `b`. -/
private def boxed (a b : List Place) : Program := withStructs
  [.decl "x" .int (some (.int 2)), .print [areaOf (ended x a) (.int 3) (ended x b)]]

#guard passes (boxed [] [.var "x"])
-- The inner struct ends the variable that the outer one reads later.
#guard !passes (boxed [.var "x"] []) && stuck (boxed [.var "x"] [])

/-! # Initializers -/

private def self (f : Name) : Place := .field (.var "self") f

/-- A program with the struct `Span`, whose initializer has the body `body` and the parameters `x`, a `mut` one, and `y`. -/
private def spanned (body main : List Stmt) : Program :=
  let init : FunDecl := ⟨"__init__", [⟨.out, "self", .struct "Span"⟩, ⟨.mutable, "x", .int⟩, ⟨.read, "y", .int⟩], .noneType, body, none, false⟩
  let span : StructDecl := { fieldwise "Span" [("size", .struct "Size"), ("n", .int)] with fieldwiseInit := false, init := some init }
  let sum : FunDecl := ⟨"sum", [⟨.read, "s", .struct "Span"⟩], .int,
    [.ret (some (.binary .add (.place (.field (.field (.var "s") "size") "h")) (.place (.field (.var "s") "n"))))], none, false⟩
  { structs := [fieldwise "Size" [("w", .int), ("h", .int)], span],
    funs := [sum, ⟨"main", [], .noneType, main, none, false⟩],
    order := [.struct 0 [.field 0, .field 1], .struct 1 [.field 0, .field 1, .init], .func 0, .func 1] }

/-- An initializer that fills each field, one of them on both ways of a branch, reads one and changes `x`. -/
private def filling (first : Expr) : List Stmt :=
  [.assign (self "size") (.call "Size" [first, y]),
    .ifElse (.binary .lt y (.int 3)) [.assign (self "n") x] [.assign (self "n") (.place (.field (self "size") "w"))],
    .assign (.var "x") (.binary .add x (.int 1))]

/-- The same, and then it changes fields that hold a value: a number, a struct and one that is assigned itself. -/
private def changing : List Stmt := filling x ++
  [.ifElse (.binary .lt x y) [.assign (self "n") (.int 7)] [], .assign (self "n") (.place (self "n")),
    .assign (self "size") (.call "Size" [y, .place (.field (self "size") "h")])]

/-- Two structs that the initializer makes from the variable that it changes. -/
private def twoSpans : List Stmt :=
  let span (k : Int) : Expr := .call "sum" [.call "Span" [x, .int k]]
  [.decl "x" .int (some (.int 2)), .print [span 2], .print [span 5, .int 0], .print [x]]

#guard (checkProgram (spanned (filling x) twoSpans)).isOk
#guard passes (elabProgram (spanned (filling x) twoSpans))
#guard
  let printed := Outcome.finished ["4", "8 0", "4"]
  prints (elabProgram (spanned (filling x) twoSpans)) == (printed, printed)
#guard passes (spanned changing twoSpans)
#guard
  let printed := Outcome.finished ["4", "12 0", "4"]
  prints (spanned changing twoSpans) == (printed, printed)
-- An initializer that ends a variable that it reads later, one that leaves a field without a value and one that reads such a field.
#guard !passes (spanned (filling (ended x [.var "x"])) twoSpans) && stuck (spanned (filling (ended x [.var "x"])) twoSpans)
#guard !passes (spanned ((filling x).take 1) twoSpans) && stuck (spanned ((filling x).take 1) twoSpans)
#guard !passes (spanned ((filling x).drop 1) twoSpans) && stuck (spanned ((filling x).drop 1) twoSpans)

end MojoGrimoireTest.Soundness.EndedValues
