import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Subset

/-!
Instantiation from `main` (#264). An unused function can hold an error
of instantiation. A live call must report it at the called body, even if
the caller also has dead code with a different error.
-/

namespace MojoGrimoireTest.Check.Instantiation

open MojoGrimoire.Check MojoGrimoire.Parse

private def bad := "def bad() -> Int:
    var k: Int = [1, 2]
    return k

def main():
"

private def verdict (body : String) : Option (Except Rejection Unit) :=
  (parseSubset (bad ++ body)).toOption.map checkProgram

#guard verdict "    print(1)
" matches some (.ok ())

#guard verdict "    while False:
        print(bad())
    if not (1 + 1 == 2):
        print(bad())
    else:
        return
    print(bad())
" matches some (.ok ())

#guard verdict "    var i = 1
    if True:
        print(bad())
    else:
        print(i[1])
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)

-- A break on one path can leave the loop, even if the other path returns.
#guard verdict "    var flag = True
    while True:
        if flag:
            break
        return
    print(bad())
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)

-- A variable is no constant (D-0014).
#guard verdict "    var flag = False
    if flag:
        print(bad())
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)

-- An operand that literals rule out is not instantiated, and neither is what it calls. One
-- that a variable, `and`, `or` or a call rules out is (D-0014).
#guard verdict "    print(True or bad() == 0)
" matches some (.ok ())
#guard verdict "    print((1 > 2) and [1] == [[1, 2, 3]])
" matches some (.ok ())
#guard verdict "    print((True or False) or bad() == 0)
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)
#guard verdict "    print(Bool(True) or bad() == 0)
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)
#guard verdict "    print(False or bad() == 0)
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)
#guard verdict "    var flag = True
    print(flag or bad() == 0)
" matches some (.error ⟨"bad", .noMatchingInit .int⟩)

-- A constructor under a dead branch never creates a temporary.
-- The same borrowed temporary in a live call invokes its destructor.
private def temporary (body : String) : Option (Except Rejection Unit) :=
  (parseSubset ("@fieldwise_init
struct D(Movable):
    var n: Int
    def __deinit__(deinit self):
        var x: Int = [1, 2]
        print(x)

def view(d: D):
    print(d.n)

def main():
" ++ body)).toOption.map checkProgram

#guard temporary "    if False:
        view(D(1))
" matches some (.ok ())

#guard temporary "    view(D(1))
" matches some (.error ⟨"D.__deinit__", .noMatchingInit .int⟩)

#guard temporary "    _ = List[D]()
" matches some (.error ⟨"D.__deinit__", .noMatchingInit .int⟩)

#guard temporary "    var d: D
    if False:
        d = D(1)
    return
" matches some (.ok ())

-- An indirect call borrows a temporary just like a direct call. A
-- conversion to a consuming parameter puts its drop in the wrapper.
#guard temporary "    var g = view
    g(D(1))
" matches some (.error ⟨"D.__deinit__", .noMatchingInit .int⟩)

#guard temporary "    var g: def(var D) thin -> None = view
    var d = D(1)
    g(d^)
" matches some (.error ⟨"D.__deinit__", .noMatchingInit .int⟩)

#guard temporary "    if False:
        var g = view
        g(D(1))
" matches some (.ok ())

end MojoGrimoireTest.Check.Instantiation
