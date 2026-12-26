import MojoGrimoire.Check.HashCalls
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Print.Source

/-!
The hashers that a program declares, once each of its declarations is valid (#2056).

What gives a hasher a value knows only that it is a `Hasher`. So each such struct gets
hidden methods with no parameters in brackets, which pass a number or a vector of one type to its
`_update_with_simd`, bytes to its `update`, and what its `finish` gives.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text of `p` without the struct `DType` of the library, which names every type of
numbers. -/
def declaredText (p : Program) : String :=
  { p with structs := p.structs.filter (·.name != "DType") }.print

/-- The types of the numbers that the hashers of `p` may be given: the integers and
`Bool`, and those of floating point only when a body passes a number itself and `p`
names the type, or it is `Float64`, that of a literal. A hash gives the bits of these
as an integer. -/
def givenNumbers (p : Program) : List NumTy :=
  let text := declaredText p
  let named (x : String) := (text.splitOn x).length > 1
  let passed := named "._update_with_simd("
  NumTy.all.filter fun t => !t.isFloat || passed && (t == .float .float64 || named t.name || named t.dtypeName)

/-- The types of the vectors of several lanes that the hashers of `p` may be given: `Bool` or a type
of numbers that `p` names, and a number of lanes that it writes last in some brackets, as in
`SIMD[DType.int8, 4]` and `v.slice[2]()`. A hash gives the bits of a floating-point lane as
an integer. -/
def givenVectors (p : Program) : List VectorTy :=
  let text := declaredText p
  let lanes := NumTy.bool :: ((text.splitOn "DType.").drop 1).filterMap fun x =>
    NumTy.ofDType? (x.takeWhile fun c => c.isAlphanum || c == '_').toString
  let lengths := (text.splitOn "]").dropLast.filterMap fun x => (x.takeEndWhile Char.isDigit).toString.toNat?
  lengths.eraseDups.flatMap fun n => ((lanes ++ lanes.map Check.hashedTy).eraseDups.map (VectorTy.mk · n)).filter fun v =>
    n > 1 && v.wellFormed

/-- The hidden methods of the hasher `sd`, whose `self` has the type `self`. -/
def hasherMethods (numbers : List NumTy) (vectors : List VectorTy) (self : Ty) : List FunDecl :=
  let passes (m to : Name) (t : Ty) : FunDecl :=
    ⟨m, [⟨.mutable, "self", self⟩, ⟨.read, "value", t⟩], .noneType,
      [.expr (.method (.var "self") to [.place (.var "value")])], none, false⟩
  numbers.map (fun t => passes (takeNumber t) "_update_with_simd" (.num t)) ++
    vectors.map (fun v => passes (takeLanes v) "_update_with_simd" v.ty) ++
    [passes takeBytes "update" byteSpan,
     ⟨takeHash, [⟨.read, "self", self⟩], .num (.int .uint64), [.ret (some (.method (.var "self") "finish" []))], none, false⟩]

/-- The program `p` where each struct that is a `Hasher` has the hidden methods
`hasherMethods`. -/
def withHasherMethods (p : Program) : Program :=
  if !p.structs.any (·.conformances.contains "Hasher") then p else
  let (numbers, vectors) := (givenNumbers p, givenVectors p)
  { p with structs := p.structs.map fun sd =>
      if sd.trait || !conformsTo p (.struct sd.name) "Hasher" then sd else
        { sd with methods := sd.methods ++ hasherMethods numbers vectors (ownType p sd.name) } }

end MojoGrimoire.Comptime
