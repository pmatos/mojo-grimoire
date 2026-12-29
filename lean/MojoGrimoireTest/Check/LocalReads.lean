import MojoGrimoire.Check.Instantiate

/-!
Repeated declarations and ordinary read arguments (#305). The allocation
tests cover the two walks separately. A list search can allocate nothing,
so also pin the action chosen for a read and test what happens when an
initializer has changed the earlier bindings.
-/

namespace MojoGrimoireTest.Check.LocalReads

open MojoGrimoire.Core MojoGrimoire.Check

private def sum : FunDecl :=
  ⟨"sum", [⟨.read, "x", .int⟩, ⟨.read, "y", .int⟩], .int, [], none, false⟩

private def prog : Program := { funs := [sum], structs := [] }

private def initial : State :=
  { vars := [], live := true, stale := [], changes := .empty, resolved := {} }

private def localInt (x : Name) : VarState :=
  ⟨x, .int, .owned, [], [], [[]], [], []⟩

private def old := Probe.Locals.of [localInt "x"]
private def inner := Probe.Locals.enter (some old) ({ localInt "x" with ty := .bool } :: old.vars)
private def changed : State :=
  { initial with vars := [localInt "y", { localInt "x" with uninit := [[]], held := [] }] }

#guard (inner.names.find "x").map (·.ty) == some .bool
#guard (Probe.Locals.enter (some inner) inner.vars).names.find "x" == inner.vars.head?
#guard (Probe.Locals.enter (some old) changed.vars.tail).names.find "x" == changed.vars[1]?
#guard (Probe.Locals.enter (some old) changed.vars).names.find "x" == changed.vars[1]?
#guard !old.names.bound initial "x"
#guard old.names.bound changed "y"

private def read (ns : Probe.Names) (x : Name) :=
  Probe.checkLeaf ns prog .call "sum" ⟨.read, "y", .int⟩ .call (.place (.var x)) none

-- With an arbitrary table this does not reduce to the ordinary linear search.
example (ns : Probe.Names) (x : Name) : read ns x = (do
    let prm : Param := ⟨.read, "y", .int⟩
    let p := Place.var x
    elementOwn "sum" .call none (checkIndices prog p (← lateLane prog prm p))
    deferMatch? none (discard (typeArg prog (.place p))) do
      expectArg .call prm.ty (← Probe.readBinding ns prog "sum" x)
      if literalOnly "sum" prm then discard (staticArg "sum" prm (← placeTy prog p))
      pure (← lateLocs prog (.place p), ← mark)) := rfl

#guard match read old.names "x" changed with
  | .error (.uninitializedUse (.var "x")) => true
  | _ => false

#guard match read old.names "y" changed with
  | .ok (([.var "y"], 0), s) => s == changed
  | _ => false

private def declare (x : Name) (e : Expr := .int 1) := Stmt.decl x .int (some e)

#guard match checkBlock prog sum [declare "x", declare "y", declare "x"] initial with
  | .error (.duplicate "x") => true
  | _ => false

#guard match checkBlock prog sum [declare "x", declare "x" (.place (.var "missing"))] initial with
  | .error (.unknownVariable "missing") => true
  | _ => false

-- Flat calls look up a callee in the growing scope. The final call tree
-- reads each binding exactly once, in reverse order of declaration.
private def declarations (n : Nat) (nested : Bool) : List Stmt :=
  let names := (List.range n).map fun i => s!"v{i}"
  let ds := names.map fun x => declare x (.call "sum" [.int 0, .int 1])
  if !nested then ds else
    let e := names.reverse.foldl (fun e x => Expr.call "sum" [e, .place (.var x)]) (.int 0)
    ds ++ [declare "total" e]

private def cost (inst nested : Bool) (n : Nat) : IO Nat := do
  let b := declarations n nested
  if b.isEmpty then throw (IO.userError "empty block")
  let s := { initial with phase := if inst then .inst else .flow }
  let before ← IO.getNumHeartbeats
  let act := if inst then discard (instBlock prog sum b) else checkBlock prog sum b
  let .ok (_, last) := act.run s | throw (IO.userError "rejected declaration")
  unless last.vars.length == b.length do throw (IO.userError "missing declarations")
  let after ← IO.getNumHeartbeats
  pure (after - before)

#eval do
  for inst in [false, true] do
    for nested in [false, true] do
      let _ ← cost inst nested 8
      let small ← cost inst nested 100
      let large ← cost inst nested 200
      unless large < 3 * small do
        throw (IO.userError s!"inst={inst}, nested={nested}: {small} → {large} heartbeats")

-- Isolate the declarations before the sum's initializer. Each `same`
-- after the first borrows a temporary whose declaration disappears
-- at instantiation. A run of typed discards binds nothing in either walk.
open MojoGrimoire.Elab in
private def unchangedCost (inst hidden : Bool) (n : Nat) : IO Nat := do
  let same : FunDecl := ⟨"same", [⟨.ref, "x", .int⟩], .int,
    [.ret (some (.place (.var "x")))], some ["x"], false⟩
  let p := { prog with funs := [same] }
  let names := (List.range n).map fun i => s!"v{i}"
  let e := names.foldl (fun e x => Expr.binary .add (.call "same" [e]) (.place (.var x)))
    (.place (.var "a"))
  let ds := if hidden then tempDecls (tempExpr p [] (0, []) e).2.2
    else List.replicate (n - 1) (declare "_")
  unless ds.length + 1 == n && (!hidden || ds.all fun d => (withDropStmt d).isEmpty) do
    throw (IO.userError "unexpected nonbinding declarations")
  let b := names.map (fun x => declare x) ++ [declare "a"] ++ ds
  let s := { initial with phase := if inst then .inst else .flow }
  let before ← IO.getNumHeartbeats
  let act := if inst then discard (instBlock p sum b) else checkBlock p sum b
  let .ok (_, last) := act.run s | throw (IO.userError "rejected nonbinding declaration")
  unless last.vars.length == n + 1 do throw (IO.userError "scope changed")
  let after ← IO.getNumHeartbeats
  pure (after - before)

#eval do
  for (inst, hidden) in [(true, true), (true, false), (false, false)] do
    let _ ← unchangedCost inst hidden 8
    let small ← unchangedCost inst hidden 100
    let large ← unchangedCost inst hidden 200
    IO.println s!"unchanged scope, inst={inst}, hidden={hidden}: {small} → {large} heartbeats"
    unless small > 0 && small < large && large < 3 * small do
      throw (IO.userError "unexpected growth for an unchanged scope")

end MojoGrimoireTest.Check.LocalReads
