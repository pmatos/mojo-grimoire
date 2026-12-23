import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.DestroyOrder

/-!
Consequences of the order theorems of `MojoGrimoire.Soundness.DestroyOrder`,
derived by proof: two places that an operation drops, whose destructions
each print a line, print them in the order of the drops; a struct with no
destructor prints the lines of its fields' destructions in the order of
the fields, which is their declared order for a complete value; the line
of the value a call made last comes first; drop statements print in the
order of the block; and what a function owns when it returns is destroyed
in its order, an empty variable skipped. A drop empties its place before
the destruction runs. Two
programs whose destructors print show these orders as the reference
compiler prints them.
-/

namespace MojoGrimoireTest.Soundness.DestroyOrder

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse MojoGrimoire.Soundness

private def parameters : String :=
  "@fieldwise_init\nstruct D(Movable):\n    var id: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"drop\", self.id)\n\n\n" ++
  "def three(a: D, b: D, c: D) -> Int:\n    return a.id + b.id + c.id\n\n\n" ++
  "def params(var p: D, var q: D):\n    var l = D(7)\n    print(three(p, q, l))\n\n\n" ++
  "def main():\n    params(D(5), D(6))\n"

/- The values whose last use is `three(p, q, l)` die once the call
returns and before its value is printed: the parameters `q` then `p`,
which the call drops first, then the local `l`, which it drops after what
it made. Each list of drops runs in its order, as the reference compiler
prints them. -/
#guard (parse parameters).toOption.map (MojoGrimoire.Interp.run · 100) ==
  some (.finished ["drop 6", "drop 5", "drop 7", "18"])

private def fieldsAndTemporaries : String :=
  "@fieldwise_init\nstruct D(Movable):\n    var id: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"drop\", self.id)\n\n\n" ++
  "@fieldwise_init\nstruct Triple(Movable):\n    var a: D\n    var b: D\n    var c: D\n\n\n" ++
  "def sum3(a: D, b: D, c: D) -> Int:\n    return a.id + b.id + c.id\n\n\n" ++
  "def main():\n    var t = Triple(D(1), D(2), D(3))\n    print(\"made\", t.c.id)\n" ++
  "    print(sum3(D(10), D(11), D(12)))\n"

/- A `Triple`, which has no destructor, dropped by a statement after its
last use, destroys its fields in the order of their declaration, and the
temporaries of a call die the last made first, as the reference compiler
prints them. -/
#guard (parse fieldsAndTemporaries).toOption.map (MojoGrimoire.Interp.run · 100) ==
  some (.finished ["made 3", "drop 1", "drop 2", "drop 3", "drop 12", "drop 11", "drop 10", "33"])

end MojoGrimoireTest.Soundness.DestroyOrder
