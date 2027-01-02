import MojoGrimoire.Core.DType
import MojoGrimoire.Parse.BuildSource

/-!
`DType` as a value of the running program (#2052), as a declaration in the
language itself.

A `DType` names a type of numbers. As the argument of a parameter in brackets
it is a value of compile time only (`MojoGrimoire.Comptime.dtypeTy`). A program
that keeps one in a variable, writes one or asks one a question has the struct
here, whose one field tells the types apart. Nothing of a program creates one
but `DType.int8`, or `.int8` where a `DType` is expected: the struct has no
initializer that a program can call
(`tests/sweep/number-generic/README.md`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What the question `m` of `DType`, as in `dt.is_integral()`, answers for the
floating-point type of the member `k`. -/
def floatAnswer? (k m : Name) : Option Bool :=
  let named (names : List String) : Bool := names.any (k.startsWith ·)
  match m with
  | "is_signed" | "is_floating_point" => some true
  | "is_unsigned" | "is_integral" => some false
  | "is_numeric" => some (!named ["float4", "float6_", "float8_e8"])
  | "is_half_float" => some (named ["float16", "bfloat16"])
  | "is_float8" => some (named ["float8"])
  | _ => none

/-- What the question `m` of `DType` answers for the member `k`
(`floatAnswer?`). `bool` is a type of none of these kinds. -/
def dtypeAnswer? (k m : Name) : Option Bool :=
  match NumTy.ofDType? k with
  | some .bool => (floatAnswer? k m).map fun _ => false
  | some (.int i) => (floatAnswer? k m).map fun _ => match m with
    | "is_signed" => i.signed
    | "is_unsigned" => !i.signed
    | m => m == "is_integral" || m == "is_numeric"
  | _ => floatAnswer? k m

/-- The questions that `dtypeAnswer?` answers. -/
def dtypeQuestions : List Name :=
  ["is_signed", "is_unsigned", "is_integral", "is_floating_point", "is_numeric", "is_half_float", "is_float8"]

/-- The bits of the exponent and of the fraction of the floating-point types whose
widths `DType` tells. -/
def floatWidths : List (Name × Nat × Nat) :=
  [("float4_e2m1fn", 2, 1), ("float6_e2m3fn", 2, 3), ("float6_e3m2fn", 3, 2), ("float8_e4m3fn", 4, 3),
   ("float8_e4m3fnuz", 4, 3), ("float8_e5m2", 5, 2), ("float8_e5m2fnuz", 5, 2), ("bfloat16", 8, 7), ("float16", 5, 10),
   ("float32", 8, 23), ("float64", 11, 52)]

/-- What the static method `m` of `DType` gives for a type with exponents of `e`
bits and fractions of `f`, whose name is `k`. A type whose name ends in `uz` has
no negative zero, and a bias that is one higher. -/
def floatWidth? (m k : Name) (e f : Nat) : Option Nat :=
  match m with
  | "exponent_width" => some e
  | "mantissa_width" => some f
  | "max_exponent" => some (2 ^ (e - 1))
  | "exponent_bias" => some (2 ^ (e - 1) - (if k.endsWith "uz" then 0 else 1))
  | _ => none

/-- The static methods that `floatWidth?` answers. -/
def widthMethods : List Name := ["exponent_width", "mantissa_width", "max_exponent", "exponent_bias"]

/-- The static method `m` of `DType` (`floatWidth?`). A type that is not listed fails when
the call is compiled. -/
def widthSource (m : Name) : String :=
  let cases := floatWidths.filterMap fun (k, e, f) => (floatWidth? m k e f).map fun n =>
    s!"if dtype == DType.{k}:\n            return {n}\n"
  s!"
    @staticmethod
    def {m}[dtype: DType]() -> Int:
        comptime {String.join (cases.intersperse "        el")}        else:
            comptime assert False
            return 0
"

/-- The static method `_from_str` of `DType`: the member that a text names, with
`DType.` before it or not. -/
def namedSource : String :=
  let cases := dtypeCodes.map fun (k, _) => s!"        if name == \"{k}\":\n            return DType.{k}\n"
  s!"
    @staticmethod
    def _from_str(name: StringSpan[_]) -> Optional[DType]:
        if name.startswith(\"DType.\"):
            return DType._from_str(name.removeprefix(\"DType.\"))
{String.join cases}        return None
"

/-- The struct `DType`, with those of its static methods that the program names,
`named`. -/
def dtypeSource (named : List Name) : String :=
  let question (m : Name) : String :=
    let yes := dtypeCodes.filter fun (k, _) => dtypeAnswer? k m == some true
    let tests := yes.map fun (_, n) => s!"self.{dtypeField} == {n}"
    s!"\n    def {m}(self) -> Bool:\n        return {" or ".intercalate tests}\n"
  let writes := dtypeCodes.map fun (k, n) =>
    s!"        if self.{dtypeField} == {n}:\n            writer.write(\"{k}\")\n"
  s!"struct DType(Equatable, Hashable, TrivialRegisterPassable, Writable):
    var {dtypeField}: UInt8

    def __eq__(self, other: DType) -> Bool:
        return self.{dtypeField} == other.{dtypeField}

    def __ne__(self, other: DType) -> Bool:
        return self.{dtypeField} != other.{dtypeField}

    def write_to(self, mut writer: Some[Writer]):
{String.join writes}
    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"DType.\", self)
" ++ String.join (dtypeQuestions.map question) ++ String.join ((widthMethods.filter named.contains).map widthSource) ++
    if named.contains "_from_str" then namedSource else ""

/-- Whether the tokens name what a text of the library declares for vectors of any type and any number of
lanes: that of `std.complex` (#2507), of `vectorMemoryNames` (#2512) or of `numberHelperNames` (#2513). -/
def usesAnyVector (toks : List Token) : Bool := toks.any fun t => match t.tok with
  | .ident x => complexNames.contains x || vectorMemoryNames.contains x || numberHelperNames.any (·.2.contains x)
  | _ => false

/-- Whether the tokens hold a `DType` elsewhere than as `DType.int8` in the
brackets of a type of numbers or of a conversion, ask a number for its
`dtype`, ask the build for one, or name a function for vectors of any type. -/
def usesDType (toks : List Token) : Bool :=
  let typed := ["SIMD", "Scalar", "cast", "bitcast", "pack_bits"]
  let rec go : Tok → Tok → List Token → Bool
    | before, last, t :: ts =>
      let applied := last == .sym "[" && typed.any (before == .ident ·) && ts.head?.any (·.tok == .sym ".")
      (t.tok == .ident "DType" && !applied) || t.tok == .ident "get_defined_dtype" || (t.tok == .ident "dtype" && last == .sym ".") || go last t.tok ts
    | _, _, [] => false
  usesAnyVector toks || go .newline .newline toks

/-- The program `prog` with the structs of `library`, a text of the library, after its own. -/
def withStructs (library : Except SyntaxError Program) (prog : Program) : Program :=
  match library with
  | .error _ => prog
  | .ok own =>
    { prog with
      structs := prog.structs ++ own.structs
      order := if prog.order.isEmpty then [] else
        prog.order ++ own.order.map fun
          | .struct i ms => Decl.struct (i + prog.structs.length) ms
          | d => d
      generics := prog.generics ++ own.generics
      signatures := prog.signatures ++ own.signatures }

/-- The program `prog` with the struct `s` of the library, whose text is
`source`, after its own, unless it declares the name. -/
def _root_.MojoGrimoire.Core.Program.withOwnStruct (prog : Program) (s : Name) (source : String) : Program :=
  let own := prog.structs.map (·.name) ++ prog.funs.map (·.name) ++ prog.constants.map (·.name)
  if own.contains s then prog else withStructs (parseRaw source) prog

/-- The program `prog`, parsed from the tokens `toks`, with the struct `DType`
after its own when it uses one as a value and declares none. -/
def withDType (toks : List Token) (prog : Program) : Program :=
  let named := toks.filterMap fun t => match t.tok with
    | .ident x => some x
    | _ => none
  if usesDType toks then prog.withOwnStruct "DType" (dtypeSource named) else prog

/-- The program `prog`, parsed from the tokens `toks`, with the type of `...` after its
own structs when a `...` is a value (`hasEllipsisValue`). -/
def withEllipsisType (toks : List Token) (prog : Program) : Program :=
  if !hasEllipsisValue toks then prog else
  let named (t : Token) : Token := if t.tok == .ident "Ellipsis" then { t with tok := .ident ellipsisType } else t
  withStructs (do pure (← parseTokens ((← lex ellipsisSource).map named)).1) prog

end MojoGrimoire.Parse
