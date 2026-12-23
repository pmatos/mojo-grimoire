import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
Programs with explicit initializers and destructors that the source check
accepts and whose explicit form passes `checkElaborated` (#38, step 6):
receiver fields built one by one, moved out and rebuilt, built on both
arms of a branch, a destructor that moves a field out, one that rebuilds a
field it moved, a destructor of `pass` statements, whose explicit form
destroys every field that needs destruction before the body, and a `ref`
bound to a call at which a field of `self` or a `mut` parameter dies.
-/

namespace MojoGrimoireTest.Check.ReceiverBodies

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

private def rechecks (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk

-- A fieldless receiver is already whole, including on an early return
-- and when a method reads it before any assignment (#161).
#guard rechecks ("struct E(Movable):\n    def __init__(out self, early: Bool):\n" ++
  "        if early:\n            return\n        self.see()\n" ++
  "    def see(self):\n        print(7)\n\ndef main():\n    var e = E(False)\n")

-- The initializer can replace its receiver. Leave the unbounded recursive
-- construction uncalled, as in the compiler probe.
#guard rechecks ("struct E(Movable):\n    def __init__(out self):\n        self = E()\n" ++
  "\ndef main():\n    print(1)\n")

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

/-- A `ref` bound to `pick(self.a, …)`, where `self.a` dies at the call
in the destructor and the old value of the `mut` parameter `z` dies at it
in the initializer. -/
private def refPick : String :=
  header ++ "def pick(ref a: W, ref b: W) -> ref[a] W:\n    return a\n\n\n" ++
  "struct P(Movable):\n    var a: W\n    var b: W\n\n" ++
  "    def __init__(out self, mut z: W):\n        self.a = W(1)\n        ref r = pick(self.a, z)\n" ++
  "        print(r.i)\n        z = W(31)\n        self.b = z.copy()\n\n" ++
  "    def __deinit__(deinit self):\n        ref q = pick(self.a, self.b)\n        print(q.i)\n\n\n" ++
  "def main():\n    var z = W(30)\n    var p = P(z)\n    print(p.a.i)\n"

#guard rechecks refPick

/-- The body of `P.__deinit__` in the explicit program. -/
private def deinitBody (src : String) : List Stmt :=
  match parseSubset src with
  | .error _ => []
  | .ok p => (((elabProgram p).structs.find? (·.name == "P")).bind (·.deinit)).getD []

#guard deinitBody (receiver fullInit "        pass\n") ==
  [.drop (.field (.var "self") "a"), .drop (.field (.var "self") "b"), .drop (.field (.var "self") "n"), .pass]

end MojoGrimoireTest.Check.ReceiverBodies
