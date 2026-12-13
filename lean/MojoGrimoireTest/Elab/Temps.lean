import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of the temporaries that a returned reference may point into (#80):
elaboration gives a temporary origin argument a hidden variable, declared
right before its statement, and it dies as a local variable declared there
would, at the last use of the reference. Each expected outcome is the
compiler's (nightly 1.3.0.dev2026111905). The programs are parsed from
text, one line per string, after the shared declarations.
-/

namespace MojoGrimoireTest.Elab.Temps

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp
open MojoGrimoire.Elab

/-- The declarations every program starts with. -/
private def decls : List String := [
  "@fieldwise_init",
  "struct P(ImplicitlyCopyable):",
  "    var v: Int",
  "    def __add__(self, o: Self) -> Self:",
  "        print(\"add\", self.v, o.v)",
  "        return P(self.v + o.v)",
  "    def __deinit__(deinit self):",
  "        print(\"drop\", self.v)",
  "def same(ref x: P) -> ref [x] P:",
  "    return x",
  "def sameBool(ref x: Bool) -> ref [x] Bool:",
  "    return x",
  "def vv(ref x: P) -> Int:",
  "    return x.v",
  "def mk(v: Int) -> P:",
  "    print(\"mk\", v)",
  "    return P(v)",
  "def first(ref xs: List[Int]) -> ref [xs] List[Int]:",
  "    return xs"]

/-- Parses a `main` whose body is the lines `ls`, after the declarations. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate (decls ++ "def main():" :: ls))).toOption

/-- Parses, checks and runs a `main` whose body is the lines `ls`. -/
private def inMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

/-- The elaborated body of a `main` whose body is the lines `ls`. -/
private def elabMain (ls : List String) : Option (List Stmt) :=
  (prog ls).bind fun p => (findFun (elabProgram p) "main").map (·.body)

private def t0 : Place := .var (tempName 0)
private def newT0 : Stmt := .decl (tempName 0) (.struct "P") none

/-- The checker's verdict on a core program, including explicit temporary
cells in an elaborated body. -/
private def rejection (p : Program) : Option CheckError :=
  match checkProgram p with
  | .error r => some r.error
  | .ok () => none

-- Borrowed temporaries are initialized by their expression before their
-- last-use drop. Recheck the actual output of the elaborator.
#guard (prog ["    ref r = same(mk(1))", "    print(7)"]).map
  (fun p => rejection (elabProgram p)) == some none
#guard (prog ["    ref xs = first([1, 2])", "    print(7)"]).map
  (fun p => rejection (elabProgram p)) == some none

-- An unused `ref` binding to a temporary origin does not extend the
-- temporary's life past the binding statement: it dies there, as the
-- compiler destroys it (#523).
#guard elabMain ["    print(\"mid\")", "    ref r = same(mk(1))", "    print(\"end\")"] ==
  some [.print [.str "mid"], newT0,
    .refDecl "r" (.call "same" [.temp (tempName 0) (.call "mk" [.int 1])]),
    .drop t0, .print [.str "end"]]

-- A temporary origin argument in a read place's index is named and dies
-- when the index is read (#377): the compiler prints `mk 1`, `drop 1`, `20`.
#guard inMain ["    var xs: List[Int] = [10, 20, 30]", "    print(xs[vv(same(mk(1)))])"] ==
  some (.finished ["mk 1", "drop 1", "20"])

-- A condition releases its cell before the next iteration fills it again.
#guard (prog ["    var i = 0", "    while vv(same(mk(i))) < 2:", "        i += 1"]).map
  (fun p => rejection (elabProgram p)) == some none

-- The right operand's temporary is never filled on the short branch.
#guard (prog ["    var b = True or vv(same(mk(3))) == 3", "    print(b)"]).map
  (fun p => rejection (elabProgram p)) == some none

private def withCell (b : List Stmt) : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, b, none, false⟩] }

private def declCell : Stmt := .decl "%0" .int none
private def fillInt : Stmt := .discard (.temp "%0" (.int 3))

#guard rejection (withCell [declCell, fillInt, .drop (.var "%0")]) == none
#guard rejection (withCell [fillInt]) == some (.unknownVariable "%0")
#guard rejection (withCell [declCell, .discard (.temp "%0" (.bool true))]) ==
  some (.typeMismatch .int .bool)
#guard rejection (withCell [.decl "local" .int none, .discard (.temp "local" (.int 3))]) ==
  some (.immutablePlace (.var "local"))
#guard rejection (withCell [declCell, fillInt, fillInt]) == some (.duplicate "%0")

-- A naked logical operation can still have an elaborated right operand.
-- A later strict drop needs the cell to be filled on the actual path.
private def condFill (op : BinOp) (left : Expr) : Expr :=
  .binary op left (.temp "%0" (.bool true))

private def afterCond (e : Expr) : Option CheckError :=
  rejection (withCell [.decl "%0" .bool none, .discard e, .drop (.var "%0")])

#guard afterCond (condFill .and (.bool false)) == some (.uninitializedUse (.var "%0"))
#guard afterCond (condFill .or (.bool true)) == some (.uninitializedUse (.var "%0"))
#guard afterCond (condFill .and (.bool true)) == none
#guard afterCond (condFill .or (.bool false)) == none
#guard afterCond (.binary .and (.bool true) (condFill .or (.bool true))) ==
  some (.uninitializedUse (.var "%0"))
#guard afterCond (.withDrops (condFill .and (.bool false)) [] [] []) ==
  some (.uninitializedUse (.var "%0"))

-- The skipped right operand does not excuse destruction of an unrelated,
-- never-filled temporary cell.
#guard rejection (withCell [declCell, .discard (.withDrops
  (.binary .and (.bool false) (.bool true)) [] [] [.var "%0"])]) ==
    some (.uninitializedUse (.var "%0"))

#guard rejection (withCell [.discard (.withDrops
  (.binary .and (.bool false) (.bool true)) [] [] [.var "%missing"])]) ==
    some (.unknownVariable "%missing")

-- A variable condition can take either path. Only conditional destruction
-- is valid after a right operand that fills this cell for one of them.
private def afterFlag (op : BinOp) (final : Stmt) : Option CheckError :=
  rejection (withCell [.decl "flag" .bool (some (.bool true)), .decl "%0" .bool none,
    .discard (condFill op (.place (.var "flag"))), final])

#guard afterFlag .and (.drop (.var "%0")) == some (.uninitializedUse (.var "%0"))
#guard afterFlag .or (.dropIfPresent (.var "%0")) == none

-- The temporary gets a hidden variable, declared before its statement, and
-- dies once `vv`, the call that last uses the reference, is done.
#guard elabMain ["    print(vv(same(P(1))))"] ==
  some [newT0, .print [.withDrops (.call "vv" [.call "same" [.temp (tempName 0)
    (.call "P" [.int 1])]]) [] [] [t0]]]
#guard inMain ["    print(vv(same(P(1))), vv(same(P(2))))"] ==
  some (.finished ["drop 1", "drop 2", "1 2"])

-- Two temporaries borrowed by one call die after it, the last made first.
#guard inMain ["    var q = same(mk(1)) + same(mk(2))", "    print(q.v)"] ==
  some (.finished ["mk 1", "mk 2", "add 1 2", "drop 2", "drop 1", "3", "drop 3"])

-- Read by value, it lives until its operation's operands are read.
#guard inMain ["    var xs: List[P] = [same(mk(1)), same(mk(2))]", "    print(len(xs))"] ==
  some (.finished ["mk 1", "mk 2", "drop 1", "drop 2", "drop 1", "drop 2", "2"])

-- In a `while` condition, it is made and destroyed on each run of it.
#guard inMain ["    var i = 0", "    while vv(same(mk(i))) < 2:", "        i += 1",
    "    print(\"end\")"] ==
  some (.finished ["mk 0", "drop 0", "mk 1", "drop 1", "mk 2", "drop 2", "end"])

-- Each loop test reads its returned reference before releasing the temporary Boolean.
#guard inMain ["    var i = 0", "    while sameBool(i < 2):", "        print(i)",
    "        i += 1", "    print(\"end\")"] == some (.finished ["0", "1", "end"])

-- Even a list of integers needs a live slot until the returned reference is read.
#guard elabMain ["    print(len(first([1, 2])))"] ==
  some [.decl (tempName 0) (.list .int) none, .print [.withDrops (.call "len" [.call "first"
    [.temp (tempName 0) (.list (.list .int) [.int 1, .int 2])]]) [] [] [t0]]]

-- An alias belongs to its branch. The other branch's temporary has no slot here.
private def siblingRefs : Option Outcome :=
  (parse ("\n".intercalate (decls ++ [
    "def show(flag: Bool):",
    "    if flag:",
    "        ref r = same(P(1))",
    "        print(r.v)",
    "    else:",
    "        ref r = same(P(2))",
    "        print(r.v)",
    "def main():",
    "    show(True)",
    "    show(False)"]))).toOption.map (run · 100000)

#guard siblingRefs == some (.finished ["1", "drop 1", "2", "drop 2"])

end MojoGrimoireTest.Elab.Temps
