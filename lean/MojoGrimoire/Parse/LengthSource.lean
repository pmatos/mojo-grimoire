import MojoGrimoire.Parse.IndexerSource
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

/-- The struct `SIMDLength` of a program with the traits `traits`. It has the method of
`Indexer` where the library's declaration of that trait is there to ask for it. -/
def lengthSource (traits : List Name) : String :=
  let method (op : BinOp) : String :=
    let m := binaryMethod op
    let value := s!"self.{lengthField} {Print.binOpText op} rhs.{lengthField}"
    if compares op then s!"\n    def {m}(self, rhs: SIMDLength) -> Bool:\n        return {value}\n"
    else s!"\n    def {m}(self, rhs: SIMDLength) -> SIMDLength:\n        return SIMDLength({value})\n"
  let indexer := if traits.contains "Indexer" && !traits.contains machineIndexName then "" else "Indexer, "
  let index := if !traits.contains machineIndexName then "" else
    s!"\n    def __mlir_index__(self) -> {machineIndexName}:\n        return {machineIndexName}(self.{lengthField})\n"
  s!"struct SIMDLength(Comparable, ImplicitlyCopyable, {indexer}TrivialRegisterPassable):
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
" ++ index ++ String.join (lengthOperators.map method)

/-- Whether the tokens name `SIMDLength`, `AddressSpace`, whose value is one, a function for vectors
of any length (`usesAnyVector`), or the member `length` of a value. -/
def usesLength (toks : List Token) : Bool :=
  toks.any (fun t => t.tok == .ident "SIMDLength" || t.tok == .ident "AddressSpace") || usesAnyVector toks ||
    (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .sym "." && b.tok == .ident "length"

/-- The program `prog`, parsed from the tokens `toks`, with the struct
`SIMDLength` after its own when it may have a value of that type. The declarations of
`withIndexer` are there already. -/
def withLength (toks : List Token) (prog : Program) : Program :=
  if usesLength toks then prog.withOwnStruct "SIMDLength" (lengthSource (prog.structs.map (·.name))) else prog

end MojoGrimoire.Parse
