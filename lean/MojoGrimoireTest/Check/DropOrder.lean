import Lean.Compiler.IR.EmitUtil
import MojoGrimoire.Check.Instantiate

/-!
Destruction order at instantiation, including repeated places and the
hidden names that disappear only after collection (#305).
-/

namespace MojoGrimoireTest.Check.DropOrder

open MojoGrimoire.Core MojoGrimoire.Check

private def dropped (x : Name) : Expr := .withDrops (.int 0) [] [] [.var x]

private def receiver : Place := .index (.deref "root" (dropped "root")) (dropped "index")

private def nested : Expr :=
  .withDrops (.method receiver "f" [.callValue .unknown (dropped "callee")
    [.temp "%0" (dropped "%0"), .binary .add (dropped "x") (dropped "y")]])
    [.var "pre"] [.var "early"] [.var "x"]

#guard stmtDrops (.assign receiver nested) ==
  ["root", "index", "root", "index", "callee", "%0", "x", "y", "pre", "early", "x"].map Place.var
#guard keptDrops (stmtDrops (.print [nested, dropped "last"])) ==
  ["root", "index", "callee", "x", "y", "pre", "early", "x", "last"].map (Stmt.drop ∘ Place.var)

-- Repeated append can reuse list cells. Its allocations can grow linearly
-- even as it walks a quadratic number of cells. Follow the compiled calls
-- from the statement to each suffix walk. For each replacement, use a
-- caller from the original mutual recursion in Change as a negative control.
open Lean IR in
run_meta do
  let env ← getEnv
  let some site := findEnvDecl env ``withDropStmt | throwError "withDropStmt is not compiled"
  unless (collectUsedDecls env [site]).contains ``stmtDrops do
    throwError "expected withDropStmt to collect the drops with stmtDrops"
  for (original, replacement, walk, control) in [
      (``exprDrops, ``DropOrder.fromExpr, ``DropOrder.expr, ``exprsDrops),
      (``placeDrops, ``DropOrder.fromPlace, ``DropOrder.place, ``exprDrops),
      (``exprsDrops, ``DropOrder.fromArgs, ``DropOrder.args, ``exprDrops)] do
    for (caller, expected, forbidden) in [
        (``stmtDrops, replacement, original),
        (replacement, walk, original),
        (control, original, replacement)] do
      let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
      let used := collectUsedDecls env [decl]
      unless used.contains expected && !used.contains forbidden do
        throwError "expected {caller} to call {expected} and avoid {forbidden}"

/-- Each nested call adds one drop. Build the tree and the groups in expected
order before measuring the statement entry used by instantiation. -/
private def cost (hidden : Bool) (n : Nat) : IO Nat := do
  let names := (List.range n).map fun i => if hidden then tempName i else s!"v{i}"
  let groups := names.map fun x => [Place.var x]
  let e := groups.foldl (fun a post =>
    Expr.withDrops (.call "add" [.call "same" [a], .int 1]) [] [] post) (.int 0)
  let s := Stmt.decl "r" (.struct "P") (some e)
  let start ← IO.getNumHeartbeats
  let ps := stmtDrops s
  unless ps.length == n do throw (IO.userError "lost a drop")
  let stop ← IO.getNumHeartbeats
  -- Keep the source lists shared through the measurement.
  unless ps == groups.flatten do throw (IO.userError "incorrect drop order")
  return stop - start

#eval do
  for hidden in [true, false] do
    let _ ← cost hidden 4
    let a ← cost hidden 128
    let b ← cost hidden 256
    IO.println s!"hidden {hidden}: statement drop allocations {a} → {b}"
    unless a > 0 && b > a && b < 3 * a do
      throw (IO.userError s!"hidden {hidden}: statement drop allocations {a} → {b}")

end MojoGrimoireTest.Check.DropOrder

/-!
Many named values die at a single site (#2484, #305). Compare the full
state with the ordinary walk, including a miss after successful drops.
-/

namespace MojoGrimoireTest.Check.NamedDrops

open MojoGrimoire.Core MojoGrimoire.Check

private def fd : FunDecl := ⟨"main", [], .noneType, [], none, false⟩

private def prog : Program :=
  { funs := [fd], structs := [
      { name := "A", fields := [], copying := .explicit, fieldwiseInit := false,
        init := none, deinit := some [.pass], methods := [] },
      { name := "B", fields := [("n", .int)], copying := .explicit, fieldwiseInit := false,
        init := none, deinit := none, methods := [] }] }

private def owner (x : Name) (t : Ty := .int) : VarState :=
  ⟨x, t, .owned, [], [], [[]], [], []⟩

private def inner : VarState :=
  { owner "x" (.struct "A") with moved := [["old"]], touched := [["f"]], pieces := [["f"]] }
private def outer := owner "x" (.struct "B")
private def y := owner "y" (.list (.struct "B"))
private def aliasVar : VarState :=
  { owner "r" (.struct "A") with access := .alias [.var "x"] [] true false }

private def start : State :=
  { vars := [inner, owner "i", y, outer, aliasVar], live := true, stale := ["s"],
    changes := .empty, phase := .inst, resolved := {}, events := [.call "earlier"] }

private def roots := ["x", "i", "y", "x", "i", "i", "i", "i", "i", "y"].map Place.var
private def drops := roots.map Stmt.drop

private def ended (v : VarState) (n : Nat) : VarState :=
  { v with uninit := [[]], held := [], moved := List.replicate n [] ++ v.moved,
           touched := [], pieces := [] }

private def expected : State :=
  let a := InstEvent.call (methodCallee "A" "__deinit__")
  let b := InstEvent.call (methodCallee "B" "__del__")
  { start with vars := [ended inner 2, ended (owner "i") 6, ended y 2, outer, aliasVar],
               events := [b, a, b, a, .call "earlier"] }

private def batch (ss : List Stmt) :=
  LocalDrops.walk prog (.of start.vars) ∅ start ss

private def agrees (ss : List Stmt) (s : State := start) : Bool :=
  match LocalDrops.tail prog fd ss s, LocalDrops.original prog fd ss s with
  | .ok (_, a), .ok (_, b) => a == b
  | .error a, .error b => a == b
  | _, _ => false

-- The most recent call is first. A repeated name sees its own earlier
-- move, even when the next binding of that name would call another body.
#guard batch drops == some expected
#guard LocalDrops.batch prog start drops == some expected
#guard (LocalDrops.required ∅ drops).map (fun names => LocalDrops.cutScope names [] start.vars)
  == some ([inner, owner "i", y], [outer, aliasVar])
#guard agrees drops
#guard match instCond prog fd (.withDrops (.bool true) [] [] roots) start with
  | .ok (some true, s) => s == expected
  | _ => false
#guard match instBlock prog fd [.discard (.withDrops (.int 0) [] [] roots)] start with
  | .ok (exit, s) => exit.fallsThrough && s == expected
  | _ => false
-- The scope for the drops includes the declaration just checked. On
-- return the frame still holds the outer binding, but no inner owner.
#guard match instBlock prog fd [.decl "fresh" .int (some (.withDrops (.int 0) [] []
    (roots ++ [.var "fresh"])))] start with
  | .ok (_, s) => s == { expected with vars := ended (owner "fresh") 1 :: expected.vars }
  | _ => false
#guard match instBlock prog { fd with result := .int }
    [.ret (some (.withDrops (.int 0) [] [] roots)), .drop (.var "missing")] start with
  | .ok (exit, s) => !exit.fallsThrough && s.vars == expected.vars &&
      s.events == .call (methodCallee "B" "__del__") :: expected.events
  | _ => false

-- A late alias records a call but leaves its binding untouched. A restart
-- from the speculative state would record every earlier call twice.
private def viaRef := drops ++ [.drop (.var "r")]
#guard (batch viaRef).isNone && agrees viaRef
#guard (LocalDrops.batch prog start viaRef).isNone
#guard match LocalDrops.tail prog fd viaRef start with
  | .ok (_, s) => s == { expected with events := .call (methodCallee "A" "__deinit__") :: expected.events }
  | _ => false

private def mixed := drops ++ [.drop (.field (.var "box") "n")]
#guard (LocalDrops.required ∅ mixed).isNone
#guard agrees mixed { start with vars := owner "box" (.struct "B") :: start.vars }
#guard agrees (drops ++ [.pass, .dropIfPresent (.var "i")])
#guard agrees drops { start with phase := .flow }
#guard agrees (drops.take 2)

private def missing := drops ++ [.drop (.var "firstMissing"), .drop (.var "secondMissing")]
#guard (batch missing).isNone && agrees missing
#guard (LocalDrops.batch prog start missing).isNone
#guard match LocalDrops.tail prog fd missing start with
  | .error (.unknownVariable "firstMissing") => true
  | _ => false
#guard match instBlock prog fd [.decl "i" .int (some (.withDrops (.int 0) [] []
    (roots ++ [.var "missing"])))] start with
  | .error (.duplicate "i") => true
  | _ => false

-- The full-scope walk and the new dispatcher agree on success.
example (s out : State) (ss : List Stmt) (inst : s.phase = .inst)
    (ok : LocalDrops.walk prog (.of s.vars) ∅ s ss = some out) :
    LocalDrops.tail prog fd ss s = .ok ((), out) := by
  have run := LocalDrops.walk_eq prog fd (.of s.vars) ∅ s out ss inst ok
  simpa only [LocalDrops.tail_eq, LocalDrops.view, Probe.Locals.of, LocalDrops.applyEdits_nil] using run

-- List searches and updates that reuse cons cells may allocate nothing.
-- Pin the branch for a successful long batch by reduction, without using
-- the equivalence theorem that would also let the ordinary walk pass.
example (s out : State) (ss : List Stmt) (inst : s.phase = .inst) (long : ss.length > 8)
    (ok : LocalDrops.batch prog s ss = some out) :
    LocalDrops.tail prog fd ss s = .ok ((), out) := by
  fail_if_success change LocalDrops.original prog fd ss s = .ok ((), out)
  simp [LocalDrops.tail, inst, long, ok]

-- Once every name is accounted for, even an unknown tail suffices.
example (rest : List VarState) (acc : List VarState) :
    LocalDrops.cutScope ∅ acc rest = (acc.reverse, rest) := by
  rw [LocalDrops.cutScope.eq_def]
  simp

-- Follow the compiled callers too. The original loop is a negative
-- control and remains available to the dispatcher for fallback.
open Lean IR in
run_meta do
  let env ← getEnv
  for (caller, expected) in [
      (``instBody, ``instIndexed), (``instIndexed, ``instLocals), (``instLocals, ``instLocal),
      (``instLocal, ``LocalDrops.sites), (``instLocal, ``instStmt),
      (``instStmt, ``LocalDrops.sites), (``instStmt, ``instCond), (``instCond, ``LocalDrops.tail),
      (``LocalDrops.sites, ``LocalDrops.tail), (``LocalDrops.tail, ``LocalDrops.batch),
      (``LocalDrops.batch, ``LocalDrops.required), (``LocalDrops.batch, ``LocalDrops.cutScope),
      (``LocalDrops.batch, ``LocalDrops.walk), (``LocalDrops.batch, ``LocalDrops.extend),
      (``LocalDrops.walk, ``LocalDrops.view), (``LocalDrops.view, ``LocalDrops.applyEdits)] do
    let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
    let used := collectUsedDecls env [decl]
    unless used.contains expected do
      throwError "expected {caller} to call {expected}"
    if caller != ``LocalDrops.tail && used.contains ``LocalDrops.original then
      throwError "unexpected ordinary walk in {caller}"
  for caller in [``LocalDrops.tail, ``LocalDrops.batch, ``LocalDrops.cutScope, ``LocalDrops.extend] do
    let some decl := findEnvDecl env caller | throwError "{caller} is not compiled"
    let used := collectUsedDecls env [decl]
    let length := used.any fun f => (``List.lengthTR).isPrefixOf f || (``List.length).isPrefixOf f
    unless length == (caller == ``LocalDrops.tail) do
      throwError "only the dispatcher's drop count should need a length (checking {caller})"
  let some ordinary := findEnvDecl env ``LocalDrops.original | throwError "missing ordinary walk"
  if (collectUsedDecls env [ordinary]).contains ``LocalDrops.walk then
    throwError "ordinary walk uses the batch"

-- The scope is built before timing. A declaration, an ordinary statement
-- and a test each end the same owners, starting at the far end of scope.
private def cost (kind n : Nat) (ordinary : Bool := false) : IO Nat := do
  let names := (List.range n).map fun i => s!"v{i}"
  let state := { start with vars := names.map fun x => owner x (.struct "A"), events := [] }
  let ps := names.reverse.map Place.var
  let e := Expr.withDrops (.int 1) [] [] ps
  let stmt := match kind with
    | 0 => Stmt.decl "result" .int (some e)
    | 1 => .discard e
    | _ => .whileLoop (.withDrops (.bool false) [] [] ps) []
  let action := if ordinary then LocalDrops.original prog fd (withDropStmt stmt)
    else discard (instBlock prog fd [stmt])
  let before ← IO.getNumHeartbeats
  let .ok (_, last) := action state | throw (IO.userError "rejected drop site")
  let after ← IO.getNumHeartbeats
  let vs := if kind == 0 then last.vars.tail else last.vars
  unless last.events.length == n && vs == state.vars.map (ended · 1) do
    throw (IO.userError "missing drops")
  let scope := if kind == 0 then owner "result" :: state.vars else state.vars
  unless (LocalDrops.walk prog (.of scope) ∅ state (ps.map .drop)).isSome do
    throw (IO.userError "measured drops require fallback")
  unless (LocalDrops.batch prog { state with vars := scope } (ps.map .drop)).isSome do
    throw (IO.userError "measured batch requires fallback")
  return after - before

#eval do
  let small ← cost 1 128 true
  let large ← cost 1 256 true
  IO.println s!"ordinary discard drops: {small} → {large} heartbeats"
  for kind in [0, 1, 2] do
    let _ ← cost kind 16
    let a ← cost kind 128
    let b ← cost kind 256
    IO.println s!"named drops site {kind}: {a} → {b} heartbeats"
    unless a > 0 && b > a && b < 3 * a do
      throw (IO.userError "unexpected growth for named drops")

-- Hold the drop count just above the dispatch boundary and grow only
-- the untouched suffix. Measure the deployed discard. As a control,
-- force the old full-scope index and reconstruction on the same input.
private def nearCost (repeated : Bool) (n : Nat) : IO (Nat × Nat) := do
  let names := (List.range (if repeated then 1 else 9)).map fun i => s!"front{i}"
  let front := names.map fun x => owner x (.struct "A")
  let rest := (List.range n).map fun i => owner s!"other{i}"
  let state := { start with vars := front ++ rest, events := [] }
  let ps := if repeated then List.replicate 9 (Place.var "front0") else names.reverse.map Place.var
  let stmt := Stmt.discard (.withDrops (.int 0) [] [] ps)
  let ss := ps.map Stmt.drop
  let before ← IO.getNumHeartbeats
  let .ok (_, last) := instBlock prog fd [stmt] state | throw (IO.userError "rejected near drops")
  let after ← IO.getNumHeartbeats
  let some full := LocalDrops.walk prog (.of state.vars) ∅ state ss
    | throw (IO.userError "full walk failed")
  let stop ← IO.getNumHeartbeats
  let changed := front.map (ended · (if repeated then 9 else 1))
  unless last.events.length == 9 && last.vars == changed ++ rest && full == last &&
      LocalDrops.batch prog state ss == some last do
    throw (IO.userError "wrong state after near drops")
  return (after - before, stop - after)

#eval do
  for repeated in [false, true] do
    let _ ← nearCost repeated 4
    let (a, oldA) ← nearCost repeated 32
    let (b, oldB) ← nearCost repeated 2048
    IO.println s!"near drops repeated {repeated}: {a} → {b} heartbeats, full scope {oldA} → {oldB}"
    unless a > 0 && 10 * b ≤ 11 * a && oldB > 2 * oldA do
      throw (IO.userError "near drops should be independent of the suffix")

end MojoGrimoireTest.Check.NamedDrops
