import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Interp.Run
import MojoGrimoire.Parse.Subset

/-!
Direct rechecks of explicit source-visible destruction, including its
timing around calls and delayed struct subscripts.
-/

namespace MojoGrimoireTest.Check.Ownership

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse

private def verdict (p : Program) : Option CheckError :=
  match checkElaborated ⟨p⟩ with
  | .error r => some r.error
  | .ok () => none

private def withMain (b : List Stmt) : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, b, none, false⟩] }

private def afterDrop (op : BinOp) (left : Expr) : Option CheckError :=
  verdict (withMain [.decl "x" .int (some (.int 1)), .decl "flag" .bool (some (.bool true)),
    .discard (.binary op left (.withDrops (.bool true) [] [] [.var "x"])),
    .print [.place (.var "x")]])

#guard afterDrop .and (.bool false) == none
#guard afterDrop .and (.bool true) == some (.uninitializedUse (.var "x"))
#guard afterDrop .or (.bool true) == none
#guard afterDrop .or (.bool false) == some (.uninitializedUse (.var "x"))
#guard afterDrop .or (.place (.var "flag")) == some (.uninitializedUse (.var "x"))
#guard verdict (withMain [.discard (.withDrops (.bool true) [.var "missing"] [] [])]) ==
  some (.unknownVariable "missing")

private def declarations : Option Program :=
  (parseSubset ("\n".intercalate [
    "@fieldwise_init", "struct W(Copyable):", "    var n: Int",
    "    def __getitem__(self, i: Int) -> Int:", "        return self.n + i",
    "    def __setitem__(mut self, i: Int, v: Int):", "        self.n = v",
    "    def add(self, i: Int) -> Int:", "        return self.n + i",
    "def plus(a: Int, b: Int) -> Int:", "    return a + b",
    "def useInt(var a: Int, b: Int) -> Int:", "    return a + b",
    "def first(w: W) -> Int:", "    return w.n",
    "def main():", "    pass"])).toOption

private def w : Place := .var "w"
private def x : Place := .var "x"

private def getter (p : Place) : Expr :=
  .call (methodCallee "W" "__getitem__") [.place p, .int 0]

private def printing (args : List Expr) : Option Program := do
  let p ← declarations
  let body := [Stmt.decl "w" (.struct "W") (some (.call "W" [.int 1])),
    .decl "x" (.struct "W") (some (.call "W" [.int 2])), .print args]
  return { p with funs := p.funs.map fun f => if f.name == "main" then { f with body } else f }

private def rejection (args : List Expr) : Option CheckError := (printing args).bind verdict
private def endW : Expr := .withDrops (getter w) [] [] [w]

-- Earlier and later ordinary operands load after getters. Another getter
-- loads in its own position among the getters.
#guard rejection [endW, getter w] == some (.uninitializedUse w)
#guard rejection [endW, .place (.field w "n")] == some (.uninitializedUse (.field w "n"))
#guard rejection [.place (.field w "n"), endW] == some (.uninitializedUse (.field w "n"))
#guard rejection [.withDrops (getter w) [] [] [], .withDrops (.int 2) [] [] [w]] ==
  some (.uninitializedUse w)
#guard rejection [.withDrops (.withDrops (getter w) [] [] []) [] [] [.var "missing"]] ==
  some (.unknownVariable "missing")

-- A getter or a free function that borrows w still needs it after its
-- arguments have been loaded. The after-call cleanup is valid.
#guard rejection [.withDrops (getter w) [w] [] []] == some (.uninitializedUse w)
#guard rejection [.withDrops (.call "first" [.place w]) [w] [] []] == some (.uninitializedUse w)
#guard (printing [endW, getter x]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["1 2"]
#guard (printing [.withDrops (.call "first" [.place w]) [] [] [w]]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["1"]

-- A getter inside a literal releases its receiver when the literal is
-- built (#762). A later call can still use it during evaluation, but
-- neither the next getter nor a place read after that release can.
private def endsInLiteral : Expr := .list (.array .int 1) [endW]
#guard (printing [endsInLiteral, .call "first" [.place w]]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["[1] 1"]
#guard rejection [endsInLiteral, getter w] == some (.uninitializedUse w)
#guard rejection [endsInLiteral, .place (.field w "n")] == some (.uninitializedUse (.field w "n"))
#guard rejection [.list (.array .int 2) [endW, getter w]] == some (.uninitializedUse w)

-- A wrapped literal is retained for print, a literal element or a binary
-- operand. Each release, including the getter's, happens exactly once.
private def wrapped : Expr := .withDrops endsInLiteral [] [] [x]
#guard rejection [wrapped] == none
#guard rejection [wrapped, .place (.field w "n")] == some (.uninitializedUse (.field w "n"))
#guard rejection [.list (.array (.array .int 1) 1) [wrapped]] == none
#guard rejection [.binary .eq wrapped (.list (.array .int 1) [.int 1])] == none

-- An unnamed scalar retains its getter for print and an owned argument.
#guard rejection [.list .int [endW]] == none
#guard rejection [.call "useInt" [.list .int [endW], .int 1]] == none
#guard rejection [.call "useInt" [.list .int [endW], getter w]] == some (.uninitializedUse w)

-- A single-element Int literal borrowed by a call retains its getter. The
-- getter in the first position is loaded before the second ends the receiver.
#guard (printing [.call "plus" [getter w, .list .int [endW]]]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["2"]
#guard rejection [.call "plus" [.list .int [endW], getter w]] == some (.uninitializedUse w)

-- A copy into a `var` argument precedes a getter, even when the getter
-- subsequently destroys the slot containing the copied scalar.
#guard (printing [.call "useInt" [.place (.field w "n"), endW]]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["2"]
#guard rejection [.method w "add" [endW]] == some (.uninitializedUse w)

-- A named scalar literal fills its cell when the enclosed getter loads.
-- An argument evaluated before that point cannot destroy the blank cell.
private def withCell (args : List Expr) : Option Program := do
  let p ← printing [.call "plus" args]
  return { p with funs := p.funs.map fun f => if f.name == "main" then
    {f with body := .decl "%0" .int none :: f.body ++ [.drop (.var "%0")]} else f }

#guard (withCell [getter w, .temp "%0" (.list .int [endW])]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["2"]
#guard (withCell [.temp "%0" (.list .int [getter w]), .withDrops (.int 2) [] [] [.var "%0"]]).bind verdict ==
  some (.uninitializedUse (.var "%0"))

-- A named literal is handed to the callee by place. Another getter at
-- the same priority may end that filled cell before parameters are bound.
private def bindsCell (endCell : Bool) (pre : List Place := []) : Option Program := do
  let later := if endCell then Expr.withDrops (getter w) [] [] [.var "%0"] else getter w
  let p ← printing [.withDrops (.call "plus" [.temp "%0" (.list .int [getter w]), later]) pre [] []]
  return {p with funs := p.funs.map fun f => if f.name == "main" then
    {f with body := .decl "%0" .int none :: f.body} else f}

#guard (bindsCell true).bind verdict == some (.uninitializedUse (.var "%0"))
#guard (bindsCell false [.var "%0"]).bind verdict == some (.uninitializedUse (.var "%0"))
#guard (bindsCell false).any fun p => (verdict p).isNone && runMain p 1000 == .finished ["2"]

-- Only the assignment's own reference can end the old target of a call
-- building in place. The reference stays live for the store.
private def viaRef (b : List Stmt) : Option Program := do
  let p ← declarations
  let body := [Stmt.decl "w" (.struct "W") (some (.call "W" [.int 1])),
    .refDecl "r" (.place w)] ++ b
  return { p with funs := p.funs.map fun f => if f.name == "main" then { f with body } else f }

private def r : Place := .var "r"
private def build (pre : List Place) := Expr.withDrops (.call "W" [.int 3]) pre [] []

#guard (viaRef [.assign r (build [r]), .print [.place (.field w "n")]]).any fun p =>
  (verdict p).isNone && runMain p 1000 == .finished ["3"]
#guard (viaRef [.assign r (build [r, r])]).bind verdict == some (.transferFromElement r)
#guard (viaRef [.discard (build [r])]).bind verdict == some (.transferFromElement r)
#guard (viaRef [.drop r]).bind verdict == some (.transferFromElement r)

-- A visit to syntactically present code after both arms return still
-- resolves names and types. It has no reachable ownership state. The
-- program has already destroyed w when checking its explicit result.
private def afterReturn (tail : Stmt) (both : Bool) : Option Program := do
  let p ← declarations
  let body := [Stmt.decl "w" (.struct "W") (some (.call "W" [.int 1])), .decl "flag" .bool (some (.bool true)),
    .ifElse (.place (.var "flag")) [.ret none] (if both then [.ret none] else []), tail]
  return {p with funs := p.funs.map fun f => if f.name == "main" then {f with body} else f}

#guard (afterReturn (.print [.place (.field w "n")]) true).any fun p =>
  match SourceProgram.ofCore? p with
  | some source => (checkSource source).toOption.any fun ir => (checkElaborated ir).isOk
  | none => false
#guard (afterReturn (.print [.place (.var "missing")]) true).bind verdict == some (.unknownVariable "missing")
#guard verdict (withMain [.decl "n" .int none, .decl "f" .bool (some (.bool true)),
  .ifElse (.place (.var "f")) [.ret none] [], .print [.place (.var "n")]]) == some (.uninitializedUse (.var "n"))

end MojoGrimoireTest.Check.Ownership
