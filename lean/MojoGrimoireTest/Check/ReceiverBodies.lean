import MojoGrimoire.Check.ElaborationDeinitProgram
import MojoGrimoire.Parse.Subset

/-!
Programs with explicit initializers and destructors that the source check
accepts and whose explicit form passes `checkElaborated` (#38, step 6):
receiver fields built one by one, moved out and rebuilt, built on both
arms of a branch, a destructor that moves a field out, one that rebuilds a
field it moved, and a destructor of `pass` statements, whose explicit
form destroys every field that needs destruction before the body.
-/

namespace MojoGrimoireTest.Check.ReceiverBodies

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

private def rechecks (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk

private def header : String :=
  "@fieldwise_init\nstruct W(Copyable):\n    var i: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"W del\", self.i)\n\n\ndef consume(var w: W):\n    print(w.i)\n\n\n"

private def receiver (init deinit : String) : String :=
  header ++ "struct P(Movable):\n    var a: W\n    var b: W\n    var n: Int\n\n" ++
  "    def __init__(out self, var x: W, y: W, c: Bool):\n" ++ init ++
  "\n    def __deinit__(deinit self):\n" ++ deinit ++
  "\n\ndef main():\n    var p = P(W(10), W(20), True)\n    print(p.n)\n"

private def fullInit : String :=
  "        self.a = x^\n        self.b = y.copy()\n        self.n = 1\n"

private def printDeinit : String := "        print(\"P del\", self.n)\n"

#guard rechecks (receiver fullInit printDeinit)
#guard rechecks (receiver (fullInit ++ "        consume(self.a^)\n        self.a = W(3)\n") printDeinit)
#guard rechecks (receiver ("        if c:\n            self.a = x^\n        else:\n            consume(x^)\n" ++
  "            self.a = W(2)\n        self.b = W(4)\n        self.n = 2\n") printDeinit)
#guard rechecks (receiver fullInit "        consume(self.a^)\n        print(self.b.i)\n")
#guard rechecks (receiver fullInit "        consume(self.a^)\n        self.a = W(5)\n        print(self.n)\n")
#guard rechecks (receiver fullInit "        if self.n > 0:\n            consume(self.b^)\n        print(self.a.i)\n")
#guard rechecks (receiver fullInit "        pass\n")

/-- The body of `P.__deinit__` in the explicit program. -/
private def deinitBody (src : String) : List Stmt :=
  match parseSubset src with
  | .error _ => []
  | .ok p => (((elabProgram p).structs.find? (·.name == "P")).bind (·.deinit)).getD []

#guard deinitBody (receiver fullInit "        pass\n") ==
  [.drop (.field (.var "self") "a"), .drop (.field (.var "self") "b"), .pass]

end MojoGrimoireTest.Check.ReceiverBodies
