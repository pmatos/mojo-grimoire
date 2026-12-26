import MojoGrimoire.Comptime.Members
import MojoGrimoire.Comptime.Reach
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.AddedInits

/-!
Declarations of one name that a type makes the same (#1917).

In a struct with a type parameter `E`, `def f(self, x: Int)` and `def f(self, x: Self.E)` are two methods,
also where `E` is `Int`. A call with an argument that is an `Int` runs the first, whose parameter takes
its argument in a register, and a call in a body where the argument has the type `E` runs the second,
whatever `E` is there (`tests/sweep/variadic-overloads/README.md`).

So the second is read as a method with parameters in brackets of its own is: it gets one, which no
call gives and which has a value already. Each instance then keeps the two apart, and the call
chooses where the body is read for all types (`MojoGrimoire.Comptime.chosenRival`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name of the parameter in brackets that tells a declaration from one that a type makes the same. -/
def equalMark : Name := "$equal"

/-- Whether `t` is a type parameter among `ps`, those of the struct around a declaration. -/
def isOwnParameter (ps : List CtParam) : Ty → Bool
  | .struct x => ps.any fun p => x == p.name || x == "Self." ++ p.name
  | _ => false

/-- Whether the types of the parameters of the initializer `fd` name each of the type parameters `xs`, so that a
call may tell them. -/
def tellsAll (xs : List Name) (fd : FunDecl) : Bool :=
  xs.all fun x => fd.params.any fun p => mentions x (Print.tyText p.ty)

/-- Whether the declaration `fd` with a parameter whose type is one of the type parameters `ps` may become the same as
`other`: their parameters have the same types but for such ones. -/
def mayBecome (ps : List CtParam) (fd other : FunDecl) : Bool :=
  let pairs := fd.params.zip other.params
  fd.params.length == other.params.length &&
    (pairs.all fun (p, q) => p.ty == q.ty || isOwnParameter ps p.ty || isOwnParameter ps q.ty) &&
    pairs.any fun (p, q) => p.ty != q.ty && isOwnParameter ps p.ty

/-- The signatures in brackets that the declarations `fds` of the name `m` of a struct with the parameters `ps` get, by
their places: those that may become the same as another. -/
def equalPlaces (ps : List CtParam) (fds : List FunDecl) : List Nat :=
  (fds.zipIdx.filter fun (fd, i) => fds.zipIdx.any fun (other, j) => i != j && mayBecome ps fd other).map (·.2)

/-- The program `p` with a parameter in brackets for each method and initializer that a type may make the same
as another (`equalMark`). A method that the language or a trait calls has none, and neither
has an initializer that converts. -/
def withEqualMarks (p : Program) : Program :=
  let new := p.structs.flatMap fun sd =>
    if sd.trait then [] else
    let ps := ((signature? p sd.name).getD {}).params
    if ps.isEmpty then [] else
    let promised (m : Name) := (conformedTraits p sd).any fun tr => tr.methods.any (·.name == m)
    let marked (m : Name) (fds : List FunDecl) := (equalPlaces ps fds).filterMap fun i =>
      let key := signatureKey (some sd.name) m i
      if (signature? p key).isSome then none
      else some (key, ({ params := [{ name := equalMark, bounds := [], ty := .int, default := some (.int 0) }] } : CtSig))
    let names := ((sd.methods.map (·.name)).filter fun m => !calledByLanguage m && !promised m).eraseDups
    let methods := names.flatMap fun m => marked m (sd.methods.filter (·.name == m))
    methods ++ if sd.implicitInits.isEmpty then marked "__init__" (writtenInits sd) else []
  if new.isEmpty then p else { p with signatures := new ++ p.signatures }

end MojoGrimoire.Comptime
