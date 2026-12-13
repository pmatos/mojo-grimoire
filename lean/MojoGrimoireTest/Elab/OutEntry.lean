import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
A blank result has no old value to drop. The drops of other parameters
and their fields can come before it, and replacing a result after its
first assignment still destroys the old value (#1193).
-/

namespace MojoGrimoireTest.Elab.OutEntry

open MojoGrimoire.Parse MojoGrimoire.Interp

private def program (body : List String) : Option Outcome :=
  let decls := ["@fieldwise_init", "struct C(Movable):", "    var id: Int",
    "    def __deinit__(deinit self):", "        print(\"drop\", self.id)",
    "@fieldwise_init", "struct W(Movable):", "    var a: C", "    var b: C",
    "    def fill(deinit self, out r: C):"]
  let main := ["def main():", "    var x = W(C(1), C(2))", "    var r = x^.fill()",
    "    print(r.id)"]
  match parse ("\n".intercalate (decls ++ body.map ("        " ++ ·) ++ main)) with
  | .error _ => none
  | .ok p => some (run p 100000)

#guard program ["r = C(3)"] == some (.finished ["drop 1", "drop 2", "3", "drop 3"])
#guard program ["r = C(4)", "r = C(3)"] ==
  some (.finished ["drop 1", "drop 2", "drop 4", "3", "drop 3"])

end MojoGrimoireTest.Elab.OutEntry
