import MojoGrimoire.Core.TextView
import MojoGrimoire.Check.Traits

/-!
Which values a call passes and returns in registers.

A declaration that may raise returns its result in memory, where one that may
not returns it in registers if its type is of that kind. That is one convention
mismatch in the choice among overloads (`MojoGrimoire.Check.Overloads`). A
result that is returned in memory in any case, such as a `String` or the value
that an initializer makes, tells no two declarations apart.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a value of the type `t` is passed by register: one used by value, a
view or a `StaticString`. -/
def inRegister (prog : Program) (t : Ty) : Bool :=
  byValueIn prog t || t == staticText || t matches .listIter _ (.view _)

/-- Whether a value of the type `t` that a call gives is returned in registers: one
that is passed so, and an optional value or a tuple of such values. `fuel` bounds
how deep one is in another. -/
def returnedInRegisters (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t => inRegister prog t || match t with
    | .struct s => (dataStruct prog s).any fun sd => passedInRegisters sd ||
        -- An optional value stands for the list of what it holds.
        (isOptionalName s || isTupleName s) && sd.fields.all fun
          | (_, .list u) => isOptionalName s && returnedInRegisters prog fuel u
          | (_, u) => returnedInRegisters prog fuel u
    | _ => false

/-- The convention mismatch that the declaration `fd` has of its own: one when it
may raise and its result is returned in registers (#1819, #1917). -/
def ownMismatch (prog : Program) (fd : FunDecl) : Nat :=
  if fd.raises && (fd.origin.isSome || returnedInRegisters prog (prog.structs.length + 1) (funSig fd false).result) then 1 else 0

/-- Whether the optional values of the type `t` hold values passed by
register. -/
def holdsRegister (prog : Program) : Ty → Bool
  | .struct s => (findStruct prog s).any fun d => match d.fields with
    | [(_, .list u)] => inRegister prog u
    | _ => false
  | _ => false

end MojoGrimoire.Check
