import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
The shared source grammar accepts ordinary parsed forms and rejects
ownership annotations even when nested in a place or an inactive declaration.
-/

namespace MojoGrimoireTest.Elab.Source

open MojoGrimoire.Core MojoGrimoire.Elab MojoGrimoire.Parse MojoGrimoire.Check

private def parsedSource (lines : List String) : Bool :=
  match parseSubset ("\n".intercalate lines) with
  | .error _ => false
  | .ok p => (SourceProgram.ofCore? p).isSome

-- The operator '%' and the literal "%" remain ordinary source, as do an
-- augmented assignment inside a loop.
#guard parsedSource ["def main():", "    var i = 3 % 2", "    while i < 2:",
  "        i += 1", "    print(i, \"%\")"]

-- A type error is still a source program.
#guard parsedSource ["def main():", "    var x: Missing = 1"]

private def readAt (e : Expr) : Expr := .place (.index (.var "xs") e)

#guard (readAt (.int 0)).sourceSyntax
#guard !(readAt (.temp "%0" (.int 0))).sourceSyntax
#guard !(readAt (.withDrops (.int 0) [] [] [])).sourceSyntax
#guard !(sourceBlock [.whileLoop (.bool true) [.ifElse (.bool true) []
  [.decl "%0" .int none]]])
#guard !(sourceBlock [.ifElse (.bool true) [.drop (.var "x")] []])
#guard !(sourceBlock [.whileLoop (.bool true) [.dropIfPresent (.var "x")]])

-- A source expression can contain a transferred receiver and a computed
-- index. Declaration ordering has a separate checker policy.
#guard (Expr.copy (.field (.transferred (.index (.var "xs") (.int 0))) "value")).sourceSyntax
private def staleOrder : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, [], none, false⟩], order := [.func 9] }
#guard (SourceProgram.ofCore? staleOrder).isSome

private def earlier : FunDecl := ⟨"__init__", [], .noneType, [.drop (.var "x")], none, false⟩
private def retainingEarlier : StructDecl := ⟨"S", [], .none, false, none, none, [], [earlier], false, [], false, [], false, [], []⟩
#guard !retainingEarlier.sourceSyntax

-- The typed source entry supplies the single lowering of this ordinary
-- fieldwise struct. Its real explicit drop passes the independent recheck.
private def structSource : Option SourceProgram := do
  let p ← (parseSubset ("\n".intercalate ["@fieldwise_init", "struct S(Movable):", "    var i: Int",
    "def main():", "    var s = S(1)", "    print(s.i)"])).toOption
  SourceProgram.ofCore? p

#guard structSource.any fun p =>
  match checkSource p with
  | .error _ => false
  | .ok ir => ir.core == (elaborateSource p).core && (checkElaborated ir).isOk

-- An owned argument whose last use before a loop is a copy ends inside
-- that copy, and the loop's assignment ends it again on each iteration. The
-- explicit program passes the recheck (generated seed 488, #38).
private def copyBeforeLoop : Option SourceProgram := do
  let p ← (parseSubset ("\n".intercalate ["@fieldwise_init", "struct S0(Copyable):",
    "    var f0: Int", "def f1(var p1: S0) -> Int:", "    var v5: S0 = p1.copy()",
    "    while False:", "        p1 = S0(0)", "    return 0", "def main():",
    "    _ = f1(S0(1))"])).toOption
  SourceProgram.ofCore? p

#guard copyBeforeLoop.any fun p =>
  match checkSource p with
  | .error _ => false
  | .ok ir =>
    (checkElaborated ir).isOk && ir.core.funs.any fun f =>
      f.name == "f1" && match f.body with
        | .decl "v5" _ (some (.withDrops _ [] [.var "p1"] [])) :: _ => true
        | _ => false

-- A bad ownership operation added to otherwise accepted explicit code is
-- rejected by the flow tier.
private def extraDrop : ElaboratedProgram :=
  ⟨{ structs := [], funs := [⟨"main", [], .noneType,
    [.decl "x" .int (some (.int 1)), .drop (.var "x"), .drop (.var "x")], none, false⟩] }⟩

#guard match checkElaborated extraDrop with
  | .ok _ => false
  | .error r => r.decl == "main" && r.error == .uninitializedUse (.var "x")

-- A hidden type is a legitimate result of desugaring. A source declaration
-- cannot introduce a struct under that marker, even in hand-built syntax.
private def structNameCase (n : Name) : Program :=
  let t := Ty.struct n
  let sd : StructDecl := ⟨n, [("i", .int)], .none, true, none, none, [], [], false, [], false, [], false, [], []⟩
  let same : FunDecl := ⟨"same", [⟨.ref, "x", t⟩], t, [.ret (some (.place (.var "x")))], some ["x"], false⟩
  let main : FunDecl := ⟨"main", [], .noneType, [.discard (.call "same" [.call n [.int 7]])], none, false⟩
  ⟨[sd], [same, main], [], [], [], [], "", [], [], [], [], []⟩

#guard (SourceProgram.ofCore? (structNameCase "_W2")).isSome
#guard !(SourceProgram.ofCore? (structNameCase "$W")).isSome
#guard !(SourceProgram.ofCore? (structNameCase "W.name")).isSome
#guard !(SourceProgram.ofCore? (structNameCase "2W")).isSome
#guard !(SourceProgram.ofCore? (structNameCase "while")).isSome
#guard (hiddenTy "W").sourceNames

private def parsedHiddenType : Bool :=
  match parseSubset ("\n".intercalate ["struct W:", "    pass", "def main():", "    var W = 3", "    var x: W"]) with
  | .error _ => false
  | .ok p => (SourceProgram.ofCore? p).isSome && p.funs.any fun f =>
      f.body.contains (.decl "x" (hiddenTy "W") none)

#guard parsedHiddenType

end MojoGrimoireTest.Elab.Source
