import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Program

/-!
The number that a `DType` holds at run time (#2052).

A `DType` names a type of numbers. Its hash is that of a `UInt8`, which tells
the number that it keeps for each type; nothing else of a program shows it
(`tests/sweep/number-generic/README.md`).
-/

namespace MojoGrimoire.Core

/-- The number that `DType` keeps for the type. -/
def dtypeCode (t : NumTy) : Nat :=
  match t.settled with
  | .bool => 1
  | .int .int => 3
  | .int .uint => 4
  | .int k => 134 + 2 * (k.width.log2 - 3) + (if k.signed then 1 else 0)
  | .float .float64 => 82
  | .float .float32 => 81
  | .float .float16 => 79
  | .float .bfloat16 => 80
  | .float .e4m3fn => 75
  | .float .e4m3fnuz => 76
  | .float .e5m2 => 77
  | .float .e5m2fnuz => 78
  | .special .e8m0fnu => 73
  | .special .e2m1fn => 64

/-- The types of numbers that `DType` names although the compiler cannot make a
number of them, each with the number that `DType` keeps for it. All three are
floating-point types of one byte. -/
def namedOnlyDTypes : List (Name × Nat) := [("float6_e2m3fn", 65), ("float6_e3m2fn", 66), ("float8_e3m4", 74)]

/-- The members of `DType` that are values, each with the number that it keeps
(`dtypeCode`). -/
def dtypeCodes : List (Name × Nat) := NumTy.all.map (fun t => (t.dtypeName, dtypeCode t)) ++ namedOnlyDTypes

/-- The number that the member `k` of `DType` keeps (`dtypeCodes`). An integer type of C, which
no program can name so, has that of the type that it turns into (#1907). -/
def memberCode? (k : Name) : Option Nat :=
  dtypeCodes.lookup k <|> (IntKind.foreign.find? (·.name.toLower == k)).map (dtypeCode <| .int ·)

/-- The value of the field of `DType` that names the type (`dtypeCode`). -/
def dtypeCodeValue (t : NumTy) : Number := .ofInt (.int .uint8) (dtypeCode t)

/-- The field of `DType` that tells which type it names (`dtypeCode`). -/
def dtypeField : Name := "_code"

/-- Whether the struct `sd` is the one of the library (`MojoGrimoire.Parse.dtypeSource`), not one that a program
declares. -/
def isLibraryDType (sd : StructDecl) : Bool := sd.name == "DType" && sd.fields == [(dtypeField, .num (.int .uint8))]

end MojoGrimoire.Core
