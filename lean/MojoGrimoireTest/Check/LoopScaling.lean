import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Cost of visiting a nest of loops whose bodies change the joined state
(#914). Each phase must scale on its own. Count allocations between
successful results, leaving parsing and elaboration outside the counts.
-/

namespace MojoGrimoireTest.Check.LoopScaling

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Elab

private def source (decl inner tail : String) (depth : Nat) : String :=
  let header := "@fieldwise_init\nstruct C(Movable):\n    var id: Int\n\n" ++
    "    def __deinit__(deinit self):\n        print(self.id)\n\n" ++
    "@fieldwise_init\nstruct W(Movable):\n    var a: C\n    var b: C\n\n" ++
    "def take(var c: C) -> C:\n    return c^\n\ndef main():\n var a = 0\n " ++ decl ++ "\n"
  let lines (n : Nat) (text : String) :=
    let indent := String.ofList (List.replicate n ' ')
    String.join ((text.splitOn "\n").map fun line => indent ++ line ++ "\n")
  let loops := List.range depth
  header ++ String.join (loops.map fun i => lines (i + 1) "while a < 0:") ++
    lines (depth + 1) inner ++
    (if tail.isEmpty then "" else String.join (loops.reverse.map fun i => lines (i + 2) tail)) ++
    " print(\"end\")\n"

private def costs (src : String) : IO (List Nat) := do
  let .ok p := parse src | throw (IO.userError "parse")
  let ir := elabProgram p
  if ir.funs.isEmpty then throw (IO.userError "elaboration")
  let start ← IO.getNumHeartbeats
  let .ok missing := checkTypes p false | throw (IO.userError "types")
  let types ← IO.getNumHeartbeats
  let .ok () := checkFlow p false missing | throw (IO.userError "flow")
  let flow ← IO.getNumHeartbeats
  let .ok () := checkInstBodies p ir false | throw (IO.userError "instantiation")
  let inst ← IO.getNumHeartbeats
  pure [types - start, flow - types, inst - flow]

/-- At twice the depth, allow the same margin as in Check.Scaling. -/
private def linear (decl inner : String) (tail : String := "") : IO Unit := do
  let small := source decl inner tail 40
  let _ ← costs small
  let first ← costs small
  let second ← costs (source decl inner tail 80)
  unless (first.zip second).all (fun (a, b) => 2 * b < 5 * a) do
    throw (IO.userError s!"{inner} (types, flow, instantiation): {first} → {second}")

#eval linear "var x: C" "x = C(a)\nprint(x.id)"
#eval linear "var w = W(C(1), C(2))" "var t = take(w.a^)\nw.a = C(t.id + 40)"
#eval linear "var w = W(C(1), C(2))" "print(w.a.id)" "w.a = C(a)"
#eval linear "var x: C" "x = C(a)" "continue"
#eval linear "var x: C" "x = C(a)" "if a < 0:\n  break"
#eval linear "var x = 1" "print(x)"

end MojoGrimoireTest.Check.LoopScaling
