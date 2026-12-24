import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of the values that must be destroyed by a call (#2051): a body is
rejected where Mojo would destroy one, on any way through it. The recorded
programs are under `tests/sweep/explicit-destruction/` and the folders beside
it.
-/

namespace MojoGrimoireTest.Check.ExplicitDestruction

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the source is accepted in which `main` has the body `body`, after
a struct `T` that opts out of `Deinitable`, with a method `close` that destroys
its value, and a function that may raise. -/
private def accepted (body : List String) : Bool :=
  let src := "struct T(not Deinitable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def close(deinit self):
        print(self.n)

def risky() raises:
    print(0)

def main() raises:
" ++ "\n".intercalate (body.map ("    " ++ ·)) ++ "\n"
  match parse src with
  | .error _ => false
  | .ok p => checkProgram p matches .ok ()

#guard accepted ["var t = T(1)", "t^.close()"]
#guard !accepted ["var t = T(1)"]
#guard !accepted ["T(1)"]
#guard accepted ["T(1).close()"]

-- Every way through the body must end the value.
#guard !accepted ["var t = T(1)", "if t.n > 0:", "    t^.close()"]
#guard accepted ["var t = T(1)", "if t.n > 0:", "    t^.close()", "else:", "    t^.close()"]

-- A call that raises is a way out too, unless the value has ended by then.
#guard !accepted ["var t = T(1)", "risky()", "t^.close()"]
#guard accepted ["var t = T(1)", "t^.close()", "risky()"]

-- An assignment destroys the old value.
#guard !accepted ["var t = T(1)", "t = T(2)", "t^.close()"]
#guard accepted ["var t = T(1)", "t^.close()", "t = T(2)", "t^.close()"]

#guard optedOut "not Movable" == some "Movable"
#guard optedOut "Movable" == none
#guard malformedEntry "not not Movable"
#guard !malformedEntry "not Movable else \"why\""

end MojoGrimoireTest.Check.ExplicitDestruction
