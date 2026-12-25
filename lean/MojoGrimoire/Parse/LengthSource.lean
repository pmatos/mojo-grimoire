import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Core.Length
import MojoGrimoire.Parse.DTypeSource
import MojoGrimoire.Print.Expr

/-!
`SIMDLength` as a value of the running program (#1813), as a declaration in the
language itself.

The number of lanes of a vector is a `SIMDLength`: the member `length` of a
vector and a parameter in brackets of that type. As an argument in brackets it
is a value of compile time only (`MojoGrimoire.Core.lengthTy`). Elsewhere it is a value of the
struct here, which has some of the operators of an `Int` and no text. It lacks `%`,
`<<`, `|` and `^`, and of the augmented operators it has two
(`tests/sweep/vector-lengths/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The struct `SIMDLength`. -/
def lengthSource : String :=
  let method (op : BinOp) : String :=
    let m := binaryMethod op
    let value := s!"self.{lengthField} {Print.binOpText op} rhs.{lengthField}"
    if compares op then s!"\n    def {m}(self, rhs: SIMDLength) -> Bool:\n        return {value}\n"
    else s!"\n    def {m}(self, rhs: SIMDLength) -> SIMDLength:\n        return SIMDLength({value})\n"
  s!"struct SIMDLength(Comparable, ImplicitlyCopyable, Indexer, TrivialRegisterPassable):
    var {lengthField}: Int

    @implicit
    def __init__(out self, value: Int):
        self.{lengthField} = value

    def {lengthToInt}(self) -> Int:
        return self.{lengthField}

    def __neg__(self) -> SIMDLength:
        return SIMDLength(-self.{lengthField})

    def __imul__(mut self, rhs: SIMDLength):
        self.{lengthField} *= rhs.{lengthField}

    def __irshift__(mut self, rhs: SIMDLength):
        self.{lengthField} >>= rhs.{lengthField}
" ++ String.join (lengthOperators.map method)

/-- Whether the tokens name `SIMDLength`, or the member `length` of a value. -/
def usesLength (toks : List Token) : Bool :=
  toks.any (·.tok == .ident "SIMDLength") ||
    (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .sym "." && b.tok == .ident "length"

/-- The program `prog`, parsed from the tokens `toks`, with the struct
`SIMDLength` after its own when it may have a value of that type. -/
def withLength (toks : List Token) (prog : Program) : Program :=
  if usesLength toks then prog.withOwnStruct "SIMDLength" lengthSource else prog

end MojoGrimoire.Parse
