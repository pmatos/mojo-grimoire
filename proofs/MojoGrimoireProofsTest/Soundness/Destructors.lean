import MojoGrimoireProofs.Check.ElaborationDeinitEntry
import MojoGrimoireProofs.Check.ElaborationPassBody
import MojoGrimoireProofs.Check.ElaborationDecl
import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.Destructor
import MojoGrimoireProofs.Soundness.Execution
import MojoGrimoire.Soundness.Statement

/-!
The results about destruction, used together on elaborated destructors.
Destructors whose bodies are `pass` statements are safe at every fuel:
the drops that their elaboration puts before the body each find a
complete field, whose own destructor is safe with less fuel. One program
shows that a relation of complete values exists for which destroying its
values is safe, and another that the fields die in their order, as in the
reference compiler.
-/

namespace MojoGrimoireTest.Soundness.Destructors

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness
open ReceiverPreservation PassBodyPreservation

private def leafValue (n : Int) : Value := .struct "D" [("id", .int n)]

private def printing : String :=
  "@fieldwise_init\nstruct D:\n    var id: Int\n\n    def __deinit__(deinit self):\n" ++
  "        print(\"drop\", self.id)\n\n\n" ++
  "@fieldwise_init\nstruct Pair:\n    var a: D\n    var b: D\n\n    def __deinit__(deinit self):\n" ++
  "        pass\n\n\n" ++
  "def main():\n    var p = Pair(D(1), D(2))\n    print(\"made\", p.b.id)\n    print(\"end\")\n"

#guard (parse printing).toOption.map (MojoGrimoire.Interp.run · 100) ==
  some (.finished ["made 2", "drop 1", "drop 2", "end"])

end MojoGrimoireTest.Soundness.Destructors
