import MojoGrimoire.Elab.ElaborateTree

/-!
Control-flow completion preserves exact live-slot and destruction order in
both production traversals. Small core statements pin behavior before the
completion policy is shared; direct interface cases pin its scheduling.
-/

namespace MojoGrimoireTest.Elab.ControlFlow

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

private def x : Place := .var "x"
private def y : Place := .var "y"
private def z : Place := .var "z"
private def sl : Slots :=
  { fieldwise := [], parts := [], aliases := [], binds := [], targets := [], kept := [] }
private def ctx : Ctx :=
  { prog := { structs := [], funs := [] }, sl, owned := [y, x, z],
    env := [("x", .struct "R"), ("y", .struct "R"), ("z", .struct "R")], params := [] }

-- A test that is no literal, so both branches can run.
private def cond : Expr := .call "cond" []
private def showX : List Stmt := [.print [.place x]]
private def showY : List Stmt := [.print [.place y]]

-- Assert each adapter's full result, rather than only their agreement.
private def both (s : Stmt) (after live : List Place) (out : List Stmt)
    (context : Ctx := ctx) : Bool :=
  let expected := (live, out)
  elabStmtLive context s after == expected &&
    elabStmtTree context s (treeStmt context.prog context.sl context.env s) after == expected

#guard both (.ifElse cond showX showY) [] [x, y]
  [.ifElse cond [.dropIfPresent y, .print [.place x], .drop x]
    [.dropIfPresent x, .print [.place y], .drop y]]

#guard both (.ifElse cond showX []) [z] [x, z]
  [.ifElse cond [.print [.place x], .drop x] [.dropIfPresent x]]

-- A protected body keeps the handler's values while it may raise. On
-- failure it releases a remaining body-only value before the handler
-- starts. On success the handler-only value is released after the body's
-- last statement that may raise: here none may, so at its start (#1592),
-- and the handler, which no error reaches, keeps nothing alive (#1593).
#guard both (.ifElse (.call "$try" []) showX showY) [] [x]
  [.ifElse (.call "$try" []) [.dropIfPresent y, .print [.place x], .drop x]
    [.dropIfPresent x, .print [.place y], .drop y], .dropIfPresent x]

-- A raise can skip the last uses of both x and y. Drop the live
-- values in ownership order and preserve z across both exits.
#guard both (.ifElse (.call "$try" []) (showX ++ showY) []) [z] [x, y, z]
  [.ifElse (.call "$try" []) [.print [.place x], .drop x, .print [.place y], .drop y]
    [.dropIfPresent y, .dropIfPresent x], .dropIfPresent y, .dropIfPresent x]

#guard both (.whileLoop (.bool true) showX) [] [x]
  [.whileLoop (.bool true) [.print [.place x]], .dropIfPresent x]

#guard both (.whileLoop (.bool true) [.loopExit .breakLoop]) [z] [z]
  [.whileLoop (.bool true) [.loopExit .breakLoop]]

-- An assigned part must remain available when its parent dies on the
-- other edge. Each edge releases it once, respecting whole-slot drops.
private def xp : Place := .field x "p"
private def partCtx : Ctx := { ctx with sl := { sl with parts := [xp] }, owned := [x, xp] }

#guard both (.ifElse cond [.assign xp (.int 1)] []) [] [x, xp]
  [.ifElse cond [.dropIfPresent xp, .assign xp (.int 1), .drop x]
    [.dropIfPresent x]] partCtx

private def t0 : Place := .var (tempName 0)
private def sameBool : FunDecl :=
  ⟨"sameBool", [⟨.ref, "a", .bool⟩], .bool, [.ret (some (.place (.var "a")))], some ["a"], false⟩
private def refCtx : Ctx :=
  { ctx with
    prog := { structs := [], funs := [sameBool] }
    owned := [t0]
    env := [(tempName 0, .bool)] }
private def refCond : Expr := .call "sameBool" [.temp (tempName 0) (.bool true)]

-- Read the Boolean reference before either edge releases its origin.
#guard both (.whileLoop refCond []) [] [t0]
  [.whileLoop refCond [.dropIfPresent t0], .dropIfPresent t0] refCtx

private def take : FunDecl :=
  ⟨"take", [⟨.owned, "a", .struct "R"⟩], .bool, [.ret (some (.bool true))], none, false⟩

-- The condition has already moved this value: neither edge destroys it.
#guard
  let c := .call "take" [.transfer x]
  both (.ifElse c [] []) [] [x] [.ifElse c [] []]
    { ctx with prog := { structs := [], funs := [take] }, owned := [x] }


-- Callbacks supply only traversal; completion owns edge policy.
#guard elabIfWith ctx (.bool true) (true, true) [] []
    (fun _ _ => []) (fun _ => []) (fun _ _ => ([x], [.pass])) (fun _ => ([y], [.pass])) ==
  ([x, y], [.ifElse (.bool true) [.dropIfPresent y, .pass] [.dropIfPresent x, .pass]])

private def guarded (name : Name) : Bool :=
  let normal := [.print [.place z]]
  elabIfWith ctx (.call name []) (true, true) [.returned] [z] (fun _ after => union [x] after) (fun after => union [y] after)
      (fun _ after => (union [x] after, [.print (after.map .place)]))
      (fun after => (union [y] after, [.print (after.map .place)])) ==
    ([x, z, y], [.ifElse (.call name []) [.print [.place y, .place z]]
      (if name == "$finally" then [.ifElse (Way.head .returned) [.print []] normal]
        else (if name == "$success" then [] else [.dropIfPresent x]) ++ normal)] ++
      if name == "$try" then [.dropIfPresent y, .dropIfPresent x] else [])

#guard guarded "$try"
#guard guarded "$success"
#guard guarded "$finally"

-- The loop supplies its own exit destinations and continuation to the
-- traversal, rather than inheriting the surrounding loop's destinations.
#guard elabLoopWith { ctx with sl := { sl with exits := { brk := [z], cont := [z] } } }
    (.bool true) [x, y] [y]
    (fun loopCtx head => (head,
      [.print (loopCtx.sl.exits.brk.map .place), .print (loopCtx.sl.exits.cont.map .place)])) ==
  ([x, y], [.whileLoop (.bool true) [.print [.place y], .print [.place x, .place y]],
    .dropIfPresent x])

-- Test temporaries are excluded from the continuation given to the body.
#guard elabLoopWith { ctx with owned := [x] }
    (.temp (tempName 0) (.bool true)) [t0, x] []
    (fun _ head => (head, [.print (head.map .place)])) ==
  ([t0, x], [.whileLoop (.temp (tempName 0) (.bool true)) [.print [.place x]],
    .dropIfPresent x])

end MojoGrimoireTest.Elab.ControlFlow
