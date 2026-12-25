import MojoGrimoire.Check.HashCalls
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Print.Source

/-!
The hashers that a program declares, once each of its declarations is valid (#2056).

What gives a hasher a value knows only that it is a `Hasher`. So each such struct gets
hidden methods with no parameters in brackets, which pass a number of one type to its
`_update_with_simd`, bytes to its `update`, and what its `finish` gives.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The types of the numbers that the hashers of `p` may be given: the integers and
`Bool`, and those of floating point only when a body passes a number itself and `p`
names the type, or it is `Float64`, that of a literal. A hash gives the bits of these
as an integer. The struct `DType` of the library names all of them, which says nothing. -/
def givenNumbers (p : Program) : List NumTy :=
  let text := { p with structs := p.structs.filter (·.name != "DType") }.print
  let named (x : String) := (text.splitOn x).length > 1
  let passed := named "._update_with_simd("
  NumTy.all.filter fun t => !t.isFloat || passed && (t == .float .float64 || named t.name || named t.dtypeName)

/-- The hidden methods of the hasher `sd`, whose `self` has the type `self`. -/
def hasherMethods (numbers : List NumTy) (self : Ty) : List FunDecl :=
  let passes (m to : Name) (t : Ty) : FunDecl :=
    ⟨m, [⟨.mutable, "self", self⟩, ⟨.read, "value", t⟩], .noneType,
      [.expr (.method (.var "self") to [.place (.var "value")])], none, false⟩
  numbers.map (fun t => passes (takeNumber t) "_update_with_simd" (.num t)) ++
    [passes takeBytes "update" byteSpan,
     ⟨takeHash, [⟨.read, "self", self⟩], .num (.int .uint64), [.ret (some (.method (.var "self") "finish" []))], none, false⟩]

/-- The program `p` where each struct that is a `Hasher` has the hidden methods
`hasherMethods`. -/
def withHasherMethods (p : Program) : Program :=
  if !p.structs.any (·.conformances.contains "Hasher") then p else
  let numbers := givenNumbers p
  { p with structs := p.structs.map fun sd =>
      if sd.trait || !conformsTo p (.struct sd.name) "Hasher" then sd else
        { sd with methods := sd.methods ++ hasherMethods numbers (ownType p sd.name) } }

end MojoGrimoire.Comptime
