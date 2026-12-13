import MojoGrimoire.Parse.Infer
import MojoGrimoire.Check.Instantiate

/-!
The truth test of an `if` or `while` condition (#195). A missing
`__bool__` comes before a copy or a use of an uninitialized value.
The expression must still type before its truth test.
-/

namespace MojoGrimoireTest.Parse.ConditionMethod

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check

private def program (body : String) : Option Program :=
  (parse ("@fieldwise_init
struct S(Movable):
    var n: Int

def f():
    pass

def main():
" ++ body)).toOption

private def rejects (body : String) (err : CheckError) : Bool :=
  (program body).any fun p => match checkProgram p with
    | .error r => r == ⟨"main", err⟩
    | .ok () => false

private def missing (t : Ty) := CheckError.missingMethod t "__bool__"

#guard rejects "    var s = S(1)
    if s:
        pass
" (missing (.struct "S"))

#guard rejects "    var s: S
    while s:
        break
" (missing (.struct "S"))

#guard rejects "    if S(1):
        pass
" (missing (.struct "S"))

#guard rejects "    var a = [1, 2]
    while a:
        break
" (missing (.array .int 2))

#guard rejects "    var u = f()
    if u:
        pass
" (missing .noneType)

#guard rejects "    while f():
        break
" (missing .noneType)

#guard rejects "    if print(1):
        pass
" (missing .noneType)

#guard rejects "    if S(z):
        pass
" (.unknownVariable "z")

#guard rejects "    if S(True):
        pass
" (.noMatchingInit (.struct "S"))

end MojoGrimoireTest.Parse.ConditionMethod
