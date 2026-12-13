import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
The first input of an instance method is the receiver, whatever its
name (#1128). The same declaration is checked when unused, found by
either spelling of a call and compared with other overloads.
-/

namespace MojoGrimoireTest.Parse.NamedReceivers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def program (method action : String) : String :=
  "@fieldwise_init\nstruct T(Copyable):\n    var n: Int\n    def " ++ method ++
  "\n\ndef main():\n    var u = T(7)\n    " ++ action

private def outcome (method action : String) : Option Outcome :=
  match parseSubset (program method action) with
  | .ok p => some (run p 100000)
  | .error _ => none

private def syntaxErr (method : String) : Bool :=
  parseSubset (program method "print(1)") matches .error (.syntax _)

private def swap (ps : String) := "swap(" ++ ps ++ ", k: Int) -> Int:\n        return t.n + k"

private def both := "print(u.swap(2), T.swap(u, 3))"

#guard outcome (swap "t: T") both == some (.finished ["9 10"])
#guard outcome (swap "t: Self") "print(1)" == some (.finished ["1"])
#guard outcome (swap "imm t: T") both == some (.finished ["9 10"])
#guard outcome (swap "ref t: T") both == some (.finished ["9 10"])
#guard outcome (swap "t") both == some (.finished ["9 10"])
#guard outcome "swap(mut t, k: Int) -> Int:\n        t.n += k\n        return t.n" both ==
  some (.finished ["9 12"])
#guard outcome "swap(t: T, self: Int) -> Int:\n        return t.n + self" both ==
  some (.finished ["9 10"])
#guard outcome "swap(t: T, k: Int) -> Int:\n        return self.n + k" both matches
  some (.rejected ⟨_, .unknownVariable "self"⟩)
#guard outcome "swap(t: T, self) -> Int:\n        return t.n + self.n" "print(1)" matches
  some (.rejected ⟨_, .invalidType .unknown⟩)
#guard outcome "swap(t: T, k) -> Int:\n        return t.n + k" "print(1)" matches
  some (.rejected ⟨_, .invalidType .unknown⟩)

private def moved := "var v = T(8)\n    print(u^.swap(2), T.swap(v^, 3))"
#guard outcome (swap "var t: T") moved == some (.finished ["9 11"])
#guard outcome (swap "deinit t: T") moved == some (.finished ["9 11"])
#guard outcome (swap "var t: T") "print(u.swap(2))" matches some (.rejected ⟨_, .implicitCopy _⟩)
#guard outcome (swap "deinit t: T") "print(u.swap(2))" matches some (.rejected ⟨_, .implicitCopy _⟩)

-- A later parameter named self has its own origin. Register-passable
-- origins fail before a bad receiver type or the argument at a call (#225).
#guard outcome "swap(t: T, mut self: Int) -> ref [self] Int:\n        return self"
  "print(1)" matches some (.rejected ⟨_, .escapingReference _⟩)
#guard outcome "swap(t, mut self: Int) -> ref [self] Int:\n        return self"
  "print(u.swap(missing))" matches some (.rejected ⟨_, .escapingReference _⟩)
#guard outcome "swap(mut t: Int) -> ref [t] Int:\n        return t"
  "print(1)" matches some (.rejected ⟨_, .escapingReference _⟩)

-- A result can precede or follow the receiver. Neither call passes it.
#guard outcome "swap(out r: Int, t: T, k: Int):\n        r = t.n + k" both ==
  some (.finished ["9 10"])
#guard outcome "swap(out r: Int, self, k: Int):\n        r = self.n + k" both ==
  some (.finished ["9 10"])
#guard outcome "swap(out r: Int, t, self: Int):\n        r = t.n + self" both ==
  some (.finished ["9 10"])
#guard outcome "swap(t: T, k: Int, out r: Int):\n        r = t.n + k" both ==
  some (.finished ["9 10"])
#guard syntaxErr "swap(out t: T, k: Int) -> Int:\n        return 2"
#guard outcome "swap(out r: Int, k: Int):\n        r = k" "print(1)" matches
  some (.rejected ⟨_, .invalidSelf _⟩)

-- A repeated signature is a duplicate, even if the receivers are named differently.
#guard outcome (swap "t: T" ++ "\n    def swap(self, k: Int) -> Int:\n        return self.n")
  "print(1)" matches some (.rejected ⟨_, .duplicate _⟩)
#guard outcome (swap "t: T" ++ "\n    def swap(self, k: Bool) -> Int:\n        return self.n")
  "print(u.swap(2), T.swap(u, True))" == some (.finished ["9 7"])
#guard outcome (swap "t: T" ++ "\n    def swap(b: Int, k: Bool) -> Int:\n        return 1")
  "print(1)" matches some (.rejected ⟨_, .invalidSelf _⟩)
#guard outcome "swap(t: Int, k: Int) -> Int:\n        return 1" both matches
  some (.rejected ⟨_, .invalidSelf _⟩)
#guard outcome "__iadd__(t: T, k: Int) -> Int:\n        return t.n + k" "print(1)" matches
  some (.rejected ⟨_, .invalidReturn _⟩)
#guard outcome "__iadd__(mut t: T, k: Int):\n        t.n += k" "u += 2\n    print(u.n)" ==
  some (.finished ["9"])

-- Operator syntax and the explicit call agree on the first input
-- even when an out result precedes it (#215).
private def addCalls := "print(u + 2, T.__add__(u, 3))"

#guard outcome "__add__(out r: Int, t: T, k: Int):\n        r = t.n + k" addCalls ==
  some (.finished ["9 10"])
#guard outcome "__add__(t: T, k: Int, out r: Int):\n        r = t.n + k" addCalls ==
  some (.finished ["9 10"])
#guard outcome "__add__(self, k: Int, out r: Int):\n        r = self.n + k" addCalls ==
  some (.finished ["9 10"])

-- An unused malformed repeat waits for the earlier body. A call resolves
-- both signatures before either body, including a missing argument type.
private def malformed (params : String) : String :=
  "swap(t: T, k: Int) -> Int:\n        return zz\n    def swap(" ++ params ++
  ") -> Int:\n        return 1"

#guard outcome (malformed "b: Int, k: Bool") "print(1)" matches
  some (.rejected ⟨_, .unknownVariable "zz"⟩)
#guard outcome (malformed "b: Int, k: Bool") "print(u.swap(2))" matches
  some (.rejected ⟨_, .invalidSelf _⟩)
#guard outcome (malformed "b: Int, k: Bool") "print(T.swap(u, 2))" matches
  some (.rejected ⟨_, .invalidSelf _⟩)
#guard outcome (malformed "t: T, self") "print(u.swap(2))" matches
  some (.rejected ⟨_, .invalidType .unknown⟩)

private def roundTrips (method : String) : Bool :=
  match parseRaw (program method "print(1)") with
  | .ok prog => prog.roundTrips
  | .error _ => false

-- Explicit `imm` keeps a receiver named `read` distinct from the removed
-- convention. A missing annotation on a later input stays missing.
#guard roundTrips "swap(imm read: T) -> Int:\n        return read.n"
#guard roundTrips "swap(t: T, self) -> Int:\n        return t.n + self.n"

end MojoGrimoireTest.Parse.NamedReceivers
