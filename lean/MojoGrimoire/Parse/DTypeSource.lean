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
number type `t`. The type of a boolean scalar is of none of these kinds. -/
def dtypeAnswer? (t : NumTy) (m : Name) : Option Bool :=
  let float (names : List String) : Bool := t.isFloat && names.any (t.dtypeName.startsWith ·)
  match m with
  | "is_signed" => some (match t with | .int k => k.signed | .bool => false | _ => true)
  | "is_unsigned" => some (match t with | .int k => !k.signed | _ => false)
  | "is_integral" => some t.isInt
  | "is_floating_point" => some t.isFloat
  | "is_numeric" => some (t != .bool && !float ["float4", "float6_"])
  | "is_half_float" => some (float ["float16", "bfloat16"])
  | "is_float8" => some (float ["float8"])
  | _ => none

/-- The questions that `dtypeAnswer?` answers. -/
def dtypeQuestions : List Name :=
  ["is_signed", "is_unsigned", "is_integral", "is_floating_point", "is_numeric", "is_half_float", "is_float8"]

/-- The struct `DType`. -/
def dtypeSource : String :=
  let question (m : Name) : String :=
    let yes := NumTy.all.filter fun t => dtypeAnswer? t m == some true
    let tests := yes.map fun t => s!"self.{dtypeField} == {dtypeCode t}"
    s!"\n    def {m}(self) -> Bool:\n        return {" or ".intercalate tests}\n"
  let writes := NumTy.all.map fun t =>
    s!"        if self.{dtypeField} == {dtypeCode t}:\n            writer.write(\"{t.dtypeName}\")\n"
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
" ++ String.join (dtypeQuestions.map question)

/-- Whether the tokens hold a `DType` elsewhere than as `DType.int8` in the
brackets of a type of numbers or of a conversion, or ask a number for its
`dtype`. -/
def usesDType (toks : List Token) : Bool :=
  let typed := ["SIMD", "Scalar", "cast", "bitcast", "pack_bits"]
  let rec go : Tok → Tok → List Token → Bool
    | before, last, t :: ts =>
      let applied := last == .sym "[" && typed.any (before == .ident ·) && ts.head?.any (·.tok == .sym ".")
      (t.tok == .ident "DType" && !applied) || (t.tok == .ident "dtype" && last == .sym ".") || go last t.tok ts
    | _, _, [] => false
  go .newline .newline toks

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
  if usesDType toks then prog.withOwnStruct "DType" dtypeSource else prog

/-- The program `prog`, parsed from the tokens `toks`, with the type of `...` after its
own structs when a `...` is a value (`hasEllipsisValue`). -/
def withEllipsisType (toks : List Token) (prog : Program) : Program :=
  if !hasEllipsisValue toks then prog else
  let named (t : Token) : Token := if t.tok == .ident "Ellipsis" then { t with tok := .ident ellipsisType } else t
  withStructs (do pure (← parseTokens ((← lex ellipsisSource).map named)).1) prog

end MojoGrimoire.Parse
