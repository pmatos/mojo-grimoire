import MojoGrimoire.Elab.BlockSteps
import MojoGrimoire.Elab.Quick.Expression
import MojoGrimoire.Elab.Temps

/-!
The expression pass on the three growing shapes of #305. Build syntax
and name the hidden origin variables before counting. Include the two
indexes, all the indexed operand searches and the ordered results. The
allocation check separately exercises the public entry through csimp.
-/

namespace MojoGrimoireTest.Elab.IndexedExpression
open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Check

private def place (x : Name) : Expr := .place (.var x)
private def v (i : Nat) : Name := s!"v{i}"
private def point := Ty.struct "P"

private def prog : Program :=
  let add : FunDecl := ⟨"__add__", [⟨.read, "self", point⟩, ⟨.read, "o", point⟩], point,
    [.ret (some (.call "P" [.binary .add (.place (.field (.var "self") "v"))
      (.place (.field (.var "o") "v"))]))], none, false⟩
  let p : StructDecl :=
    { name := "P", fields := [("v", .int)], copying := .explicit, fieldwiseInit := true,
      init := none, deinit := none, methods := [add] }
  let same : FunDecl := ⟨"same", [⟨.ref, "x", point⟩], point, [.ret (some (place "x"))], some ["x"], false⟩
  let pick : FunDecl := ⟨"pick", [⟨.ref, "x", .int⟩, ⟨.ref, "y", .int⟩, ⟨.read, "b", .bool⟩], .int,
    [.ifElse (place "b") [.ret (some (place "x"))] [], .ret (some (place "y"))], some ["x", "y"], false⟩
  let rd : FunDecl := ⟨"rd", [⟨.read, "x", .int⟩], .int, [.ret (some (place "x"))], none, false⟩
  { structs := [p], funs := [same, pick, rd] }

private def exampleOf (vars : TyEnv) (e : Expr) : Ctx × Expr :=
  let (out, temps) := tempExpr prog vars (0, []) e
  let env := temps.2.map (fun (i, t) => (tempName i, t)) ++ vars
  ({ prog, sl := slotsOf [] [] [], owned := env.map fun p => .var p.1, env, params := [] }, out)

private def picks (n : Nat) : Ctx × Expr :=
  let vars := (List.range (n + 1)).reverse.map fun i => (v i, Ty.int)
  let e := (List.range n).foldl (fun x i => .call "pick" [x, place (v (i + 1)), .bool true]) (place (v 0))
  exampleOf vars (.call "rd" [e])

private def sums (named binary : Bool) (n : Nat) : Ctx × Expr :=
  let names := if named then (List.range n).reverse.map (fun i => (v i, point)) else []
  let e := (List.range n).foldl (fun x i =>
    let a := Expr.call "same" [x]
    let b := if named then place (v i) else .call "P" [.int 1]
    if binary then .binary .add a b else .call (methodCallee "P" "__add__") [a, b]) (place "a")
  exampleOf (names ++ [("a", point)]) e

private def equivalent (input : Ctx × Expr) (after : List Place) (top := false) : Bool :=
  let (ctx, e) := input
  let r := (Quick.evaluate ctx top e after).value
  let old := elabPrepared ctx top e after
  r.out == old.out && r.uses == old.uses && r.dropped == old.dropped && r.transferred == old.transferred

#guard equivalent (picks 4) [.var (v 1)]
#guard equivalent (sums true false 4) [.var "a"]
#guard equivalent (sums false false 4) [.var (tempName 0)]
#guard equivalent (sums true true 4) []

-- A covered group can contain the same slot repeatedly, and one
-- missing from ownership. A value load retains just the owned slots.
private def repeated : Ctx × Expr :=
  let (ctx, e) := picks 4
  let sl := { ctx.sl with aliases := [(v 0, [.var "u", .var "u", .var (v 1)])] }
  ({ ctx with sl, owned := .var (v 1) :: ctx.owned }, e)

#guard equivalent repeated []
#guard equivalent repeated [.var (v 1)]
#guard (Quick.evaluate repeated.1 false repeated.2 []).value.uses ==
  [.var "u", .var "u", .var (v 1), .var (v 2), .var (v 3), .var (v 4)]
#guard (Quick.evaluate repeated.1 false repeated.2 []).value.dropped ==
  [.var (v 1), .var (v 4), .var (v 3), .var (v 2), .var (v 1)]

-- The first binding determines whether a sequence comparison reads
-- a variable by value. Exercise the top-level and delayed paths as well.
private def shadowed : Ctx :=
  { repeated.1 with env := [("xs", .list .int), ("xs", .int)] }

#guard equivalent (shadowed, .binary .eq (place "xs") (place "xs")) [] true
#guard equivalent (sums true false 4) [] true
#guard equivalent (sums false false 4) [] true
#guard equivalent (repeated.1, .call (turnedCallee [1, 0, 2] "pick")
  [repeated.2, place (v 1), .bool false]) []
#guard equivalent (repeated.1, .call "rd" [markLate (.var (v 1)) repeated.2]) []
#guard equivalent (repeated.1, .unary .neg (.transfer (.var (v 1)))) []
#guard equivalent (repeated.1, .binary .and (.bool false) repeated.2) []

private def cost (input : Ctx × Expr) : IO (Nat × Nat) := do
  let (ctx, e) := input
  let r := Quick.evaluate ctx false e []
  let groups := (Quick.reads ctx.sl e).read
  let hidden := Quick.filled e
  unless groups.value == r.value.uses && hidden.reverse == ctx.owned.filter (fun q => isTempName (rootOf q)) do
    throw (IO.userError "the separate walks gave different uses or temporary order")
  unless Quick.nested e && r.value.uses.length == ctx.owned.length &&
      r.value.dropped.length == ctx.owned.length && r.value.transferred.isEmpty do
    throw (IO.userError s!"owned {ctx.owned.length}, used {r.value.uses.length}, dropped {r.value.dropped.length}")
  let start ← IO.getNumHeartbeats
  let out := elabExpr ctx false e []
  unless out.dropped == r.value.dropped && out.uses == r.value.uses do
    throw (IO.userError "the public expression entry gave different uses or drops")
  let stop ← IO.getNumHeartbeats
  return (r.work + groups.work + hidden.length, stop - start)

-- A constant live list may be read at every field operand. A chain of
-- empty emitters does work that heartbeats and the slot count both miss.
-- Double reversal preserves a tail but cannot reduce on a variable.
private def empty : Quick.Sequence :=
  ⟨fun ps => ps.reverse.reverse, by simp, true, by simp⟩

private def singleton := Quick.Sequence.ofList [.var "p"]

example (ps : List Place) : (empty.join singleton).push ps = .var "p" :: ps := by
  fail_if_success change empty.push (singleton.push ps) = .var "p" :: ps
  rfl

example (ps : List Place) : (singleton.join empty).push ps = .var "p" :: ps := by
  fail_if_success change singleton.push (empty.push ps) = .var "p" :: ps
  rfl

example (g : Quick.Groups) : (Quick.Groups.one []).combine g = g := rfl
example (p : Place) : (Quick.Groups.one [p]).combine (.one []) = .one [p] := rfl

/-- An empty right subtree, a repeated read in both arguments, and a
field that forces the inherited live list at every level. The outer
call selects the indexed entry even for nesting on the right. -/
private def fixed (first second : Expr) (right : Bool) (live : List Place) (n : Nat) :
    IO (Nat × Nat) := do
  let f : FunDecl := ⟨"f", [⟨.read, "x", .int⟩, ⟨.read, "y", .int⟩], .int,
    [.ret (some (place "x"))], none, false⟩
  let ctx : Ctx :=
    { prog := { prog with funs := [f] }, sl := slotsOf [] [] [],
      owned := live, env := [("a", .int), ("p", point)], params := [] }
  let inner := (List.range n).foldl (fun x _ =>
    if right then .call "f" [first, x] else .call "f" [x, second]) (if right then second else first)
  let e := Expr.call "f" [inner, .int 0]
  let r := Quick.evaluate ctx false e live
  unless Quick.nested e && r.value.uses == live && r.value.dropped.isEmpty &&
      r.value.transferred.isEmpty && r.value.out == e do
    throw (IO.userError s!"unexpected uses or releases at depth {n}")
  let start ← IO.getNumHeartbeats
  let out := elabExpr ctx false e live
  unless out.uses == live && out.dropped.isEmpty do
    throw (IO.userError "the public entry changed fixed live slots")
  let stop ← IO.getNumHeartbeats
  return (r.work, stop - start)

-- A receiver contributes its temporaries before the arguments. Releases
-- retain the order and multiplicity of the candidates, even in an index.
private def receiver := Expr.method (.deref "r" (.temp "t" (.int 0))) "g" [.temp "u" (.int 1)]
private def locals : List Place := [.var "u", .var "x", .var "t", .var "u"]

#guard Quick.filled receiver == [.var "t", .var "u"]
#guard (Quick.temporaryDrops repeated.1 receiver locals).value == [.var "u", .var "t", .var "u"]
#guard (Quick.temporaryDrops { repeated.1 with indexOwned := true, owned := [.var "x"] }
  receiver locals).value == locals

/-- A declaration releases its named last operand with the statement,
while a hidden temporary dies with the operation. Count the collection
performed inside the top-level operation itself. -/
private def declaration (named : Bool) (n : Nat) : IO (Nat × Nat) := do
  let (ctx, e) := sums named false n
  let ctx := ctx.valueOf e
  let inner := Quick.evaluate ctx false e []
  let top := Quick.evaluate ctx true e []
  let expected := if named then inner.value.dropped.filter (· != .var (v (n - 1)))
    else inner.value.dropped
  unless top.value.dropped == expected && top.value.uses == inner.value.uses &&
      top.work ≥ inner.work + n do
    throw (IO.userError s!"declaration at {n}: work {inner.work} → {top.work}, drops {top.value.dropped.length}")
  let start ← IO.getNumHeartbeats
  let out := elabExpr ctx true e []
  unless out.dropped == expected && out.uses == top.value.uses do
    throw (IO.userError "the public declaration entry gave different uses or drops")
  let stop ← IO.getNumHeartbeats
  return (top.work, stop - start)

private def scaling (name : String) (measure : Nat → IO (Nat × Nat)) (n : Nat) : IO Unit := do
  let _ ← measure 4
  let (a, c) ← measure n
  let (b, d) ← measure (2 * n)
  IO.println s!"{name}: work {a} → {b}, allocations {c} → {d}"
  unless a > 0 && b > a && b < 3 * a && c > 0 && d > c && d < 3 * c do
    throw (IO.userError s!"{name}: work {a} → {b}, allocations {c} → {d}")

#eval do
  scaling "returned origins" (cost ∘ picks) 64
  scaling "named operands" (cost ∘ sums true false) 64
  scaling "temporary operands" (cost ∘ sums false false) 64
  scaling "binary operations" (cost ∘ sums true true) 64
  scaling "named declaration" (declaration true) 64
  scaling "temporary declaration" (declaration false) 64
  scaling "empty right uses" (fixed (.int 0) (.int 0) true []) 64
  scaling "repeated right uses" (fixed (place "a") (place "a") true [.var "a"]) 64
  scaling "live field" (fixed (.int 0) (.place (.field (.var "p") "v")) false [.var "p"]) 64

/-- Each operation ends one more reference and keeps its assigned
part whole. The next operation inherits the resulting live slots.
Include both the initial build and the final materialization. -/
private def series (n : Nat) : Nat × Nat :=
  let slots := (List.range n).map fun i => Place.var (v i)
  let owned := slots.flatMap fun p => [p, .field p "f"]
  let idx := OwnedIndex.build owned
  let old := slots.foldl (fun (after, cost) p =>
    let d := OperandDeaths.drops owned [([p], false)] after
    (d.value.2.2, cost + d.work)) ([], 0)
  let new := slots.foldl (fun (after, cost) p =>
    let d := Quick.deaths idx.value [([p], false)] after
    (d.live, cost + d.work)) (Quick.Live.start [], idx.work)
  if old.1 == new.1.list then (old.2, new.2 + new.1.idx.size) else (0, 0)

#eval do
  let (a, c) := series 128
  let (b, d) := series 256
  unless a > 0 && b ≥ 3 * a && c > 0 && d < 3 * c && d < b do
    throw (IO.userError s!"owned slots and their parts: scan {a} → {b}, indexed {c} → {d}")

-- A move excludes exactly its slot, a release also excludes descendants.
-- Distinct places with equal field paths remain distinct at the terminal.
private def x := Place.var "x"
private def y := Place.var "y"
private def field := Place.field x "f"
private def sub := Place.index x (.int 0)

#guard (Quick.surviving [x, field, y, y, sub] [x] [sub]).value == [y, y]
#guard (Quick.surviving [x, field, y, y, sub] [] [x]).value == [y, y, sub]
#guard (Quick.surviving [x, field, y, y, sub] [x] []).value == [field, y, y, sub]
#guard (Quick.plus [x, x] [x, y, y]).value == [x, x, y, y]
#guard Quick.deathsAt (slotsOf [] [] []) (.decl "x" .int (some (place "x"))) [x] [] == [x]
#guard (Quick.statement repeated.1.sl (.refDecl "r" (place (v 0)))).value == []
#guard (Quick.statement repeated.1.sl (.print [repeated.2, place (v 1)])).value ==
  [.var "u", .var "u", .var (v 1), .var (v 2), .var (v 3), .var (v 4)]

/-- Exercise the entire statement. The two declarations have a following
read of the result, the print has no continuation. Count the traversal
and realization of the live layer separately from the expression test
above. The old lower bound counts only filtering the uses against the
actual inner destructions. No operand moves in these three programs. -/
private def statementCost (fixture : Ctx × Expr) (decl : Bool) : IO (Nat × Nat × Nat) := do
  let (base, e) := fixture
  let after := if decl then [Place.var "r"] else []
  let ctx := { base with owned := after ++ base.owned }
  let s := if decl then Stmt.decl "r" point (some e) else .print [e]
  let expr := Quick.evaluate (if decl then ctx.valueOf e else ctx) decl e after
  let used := Quick.statement ctx.sl s
  let gone := expr.value.dropped
  let old := Counted.outside gone used.value
  let remaining := Quick.surviving used.value [] gone
  let owned := OwnedIndex.build ctx.owned
  let live := LiveLayers.start after
  let start ← IO.getNumHeartbeats
  let step := BlockPlan.straight ctx owned.value live.value s
  let entry := step.value.1.read
  let stop ← IO.getNumHeartbeats
  let out := if decl then Stmt.decl "r" point (some expr.value.out) else .print [expr.value.out]
  unless used.value == expr.value.uses && used.value == entry.value &&
      used.value.length == base.owned.length && (movesStmt ctx.sl s).isEmpty &&
      remaining.value == old.value && gone.length + 1 ≥ used.value.length &&
      step.value.2 == out :: old.value.map Stmt.drop && step.work ≥ remaining.work do
    throw (IO.userError s!"statement uses {used.value.length}, inner deaths {gone.length}, releases {old.value.length}")
  return (old.work, owned.work + live.work + step.work + entry.work, stop - start)

private def statementScaling (name : String) (make : Nat → Ctx × Expr) (decl : Bool) : IO Unit := do
  let (a, c, u) ← statementCost (make 64) decl
  let (b, d, v) ← statementCost (make 128) decl
  IO.println s!"{name}: old filter {a} → {b}, statement work {c} → {d}, allocations {u} → {v}"
  unless a > 0 && b ≥ 3 * a && c > 0 && d > c && d < 3 * c && u > 0 && v > u && v < 3 * u do
    throw (IO.userError s!"{name}: unexpected growth")

#eval do
  statementScaling "print of returned origins" (fun n => picks (n - 1)) false
  statementScaling "declaration with named operands" (sums true false) true
  statementScaling "declaration with temporary operands" (sums false false) true

end MojoGrimoireTest.Elab.IndexedExpression
