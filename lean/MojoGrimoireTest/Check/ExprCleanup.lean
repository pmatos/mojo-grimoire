import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
Releases inside expressions that the direct recheck of the explicit program
accepts (#38). A `List[Int](range(…))` whose `range` call reads the last
use of a variable releases that variable once the arguments of `range`
are read. An assignment through a local reference to a call or a method
call destroys the old target in place before the call.
-/

namespace MojoGrimoireTest.Check.ExprCleanup

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

/-- The source passes `checkSource` and its elaboration passes
`checkElaborated`. -/
private def rechecks (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk

/-- The body of `main` in the elaborated program. -/
private def mainBody (src : String) : List Stmt :=
  match parseSubset src with
  | .error _ => []
  | .ok p => ((elabProgram p).funs.find? (·.name == "main")).elim [] (·.body)

/-- The elaborated `range` call of `main` carries a release. -/
private def releasesAtRange (src : String) : Bool :=
  (mainBody src).any fun
    | .print [.call "len" [.listInit _ [.withDrops (.call "range" _) (_ :: _) _ _]]] => true
    | .decl _ _ (some (.listInit _ [.withDrops (.call "range" _) (_ :: _) _ _])) => true
    | _ => false

/-- Every assignment to `r` in `main` destroys `r` in place before its call
or method call. -/
private def replacesInPlace (src : String) : Bool :=
  let stores := (mainBody src).filterMap fun | .assign (.var "r") e => some e | _ => none
  !stores.isEmpty && stores.all fun
    | .withDrops (.call ..) [.var "r"] [] [] | .withDrops (.method ..) [.var "r"] [] [] => true
    | _ => false

private def header : String :=
  "@fieldwise_init\nstruct P(Copyable):\n    var x: Int\n\n"

private def oneBound : String :=
  header ++ "def main():\n    var p = P(1)\n    print(len(List[Int](range(p.x, 3))))\n"

private def twoBounds : String :=
  header ++ "def main():\n    var p = P(1)\n    var q = P(2)\n" ++
    "    var l = List[Int](range(p.x, q.x))\n    print(len(l))\n"

private def throughReference : String :=
  "struct Res(Movable):\n    var id: Int\n\n" ++
  "    def __init__(out self, id: Int):\n        self.id = id\n\n" ++
  "    def __deinit__(deinit self):\n        print(\"drop\", self.id)\n\n" ++
  "    def bumped(self, k: Int) -> Res:\n        return Res(self.id + k)\n\n\n" ++
  "def make(k: Int) -> Res:\n    return Res(k)\n\n\n" ++
  "def main():\n    var s = Res(1)\n    var t = Res(2)\n    ref r = s\n" ++
  "    r = make(r.id + 1)\n    r = t.bumped(r.id)\n    print(s.id)\n"

#guard releasesAtRange oneBound
#guard rechecks oneBound
#guard releasesAtRange twoBounds
#guard rechecks twoBounds
#guard replacesInPlace throughReference
#guard rechecks throughReference

end MojoGrimoireTest.Check.ExprCleanup
