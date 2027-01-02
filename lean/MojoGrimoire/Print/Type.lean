import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.WrittenValue
import MojoGrimoire.Core.AnyTrait
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Formal
import MojoGrimoire.Core.ReferenceResult
import MojoGrimoire.Core.Raising
import MojoGrimoire.Core.StaticTuple

/-! Printing types, strings, the conventions of parameters and the names of atomic operations. -/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

/-- The keyword of an argument convention, with the space after it: none
for `read`, which Mojo writes with no keyword. -/
def convText : Conv → String
  | .read => ""
  | .mutable => "mut "
  | .owned => "var "
  | .ref => "ref "
  | .out => "out "
  | .deinit => "deinit "

/-- Use an explicit `imm` when the first name would be read as a
convention or as the removed spelling `read`. For an unnamed parameter
of a function type, the name can be the type itself. -/
def paramConvText (c : Conv) (first : Name) : String :=
  if c == .read && ["imm", "mut", "out", "deinit", "read"].contains first then "imm "
  else convText c

/-- A double-quoted string. Fixed-width escapes for control characters
remain unambiguous even when a digit follows. -/
def stringText (s : String) : String :=
  let body := s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      if c.toNat < 32 || c.toNat == 127 then
        ((acc ++ "\\x").push (c.toNat / 16).digitChar).push (c.toNat % 16).digitChar
      else acc.push c) "\""
  body.push '"'

/-- The place that an origin names, as Mojo writes it: any index stands for all
those of a list or an array. A value there has a text of its own (`spelledText`). -/
def originPartText (p : OriginPart) : String :=
  spelledText p.root ++ String.join (p.steps.map fun
    | .field f => "." ++ f
    | .element | .index => "[0]"
    | .indexBy i => "[" ++ i.show ++ "]"
    | .pointee => "[]"
    | .origin => ".origin"
    | .mut _ => "")

/-- The origin of a pointer type, as Mojo writes it. One that is left to what
is passed for a parameter (`MojoGrimoire.Core.originName?`) is written by
the name of the origin parameter. -/
def originText (kind : PointerKind) : PointerOrigin → String
  | .open => "_"
  | .untracked => if kind == .reading then "ImmUntrackedOrigin" else "MutUntrackedOrigin"
  | .any => if kind == .reading then "ImmUnsafeAnyOrigin" else "MutUnsafeAnyOrigin"
  | .static => "ImmStaticOrigin"
  | .parts [⟨x, steps⟩] =>
    if let some o := originName? x then o
    else if steps.getLast? == some .origin then originPartText ⟨x, steps⟩
    else s!"origin_of({originPartText ⟨x, steps⟩})"
  | .parts ps => s!"origin_of({", ".intercalate (ps.map originPartText)})"

/-- An effect as Mojo writes it, after a space. What stands after `$` in the text of an `abi` is
written as it is. -/
def effectText : Effect → String
  | .plain => ""
  | .mayRaise => " raises"
  | .abiC => " abi(\"C\")"
  | .abi text => if text.startsWith "$" then (text.drop 1).toString else
      " abi(" ++ (if text.startsWith "." then text else stringText text) ++ ")"

/-- The type of a value of the struct `s` with the origins `os`, each as Mojo
writes it: the origins stand before the other arguments of `s`, as in the
declaration (`withOriginParams`), but after them in the library's `_DLCallable[R, o]`. A struct whose arguments are all left to the
value is written with its name alone. -/
def heldTypeText (s : Name) (os : List String) : String :=
  -- A type of the library names its origins where they stand
  -- (`MojoGrimoire.Check.heldSlot`).
  if (s.splitOn s!"{heldSlotStart}0`").length > 1 then
    os.zipIdx.foldr (fun (o, k) s => s.replace s!"{heldSlotStart}{k}`" o) s
  else if s.endsWith "[]" then (s.dropEnd 1).toString ++ ", ".intercalate os ++ "]"
  else if isOpenedFunction s then (s.dropEnd 1).toString ++ ", " ++ ", ".intercalate os ++ "]"
  else if s.endsWith "]" then
    let base := (s.takeWhile (· != '[')).toString
    base ++ "[" ++ ", ".intercalate os ++ ", " ++ (s.drop (base.length + 1)).toString
  else if os.all (· == "_") then s
  else s ++ "[" ++ ", ".intercalate os ++ "]"

/-- The type `t`, which Mojo writes as `text`, as an argument in brackets, where a struct says with `_` that it
leaves out its origins: `List[V[_]]` is the type of a parameter, and `List[V]` none (#2509). -/
def insideText (t : Ty) (text : String) : String :=
  match t with
  | .struct s =>
    let (b, os) := heldParts s
    if !os.isEmpty && !b.contains '[' && os.all (·.2 == .open) then
      b ++ "[" ++ ", ".intercalate (os.map fun _ => "_") ++ "]"
    else text
  | _ => text

mutual
/-- A type as Mojo writes it. `unknown` is a type that the program leaves
implicit: it is `None` as the argument of `List` or `Array`, where the
parser reads `None` so (`typeArgument`). A function type is written
`def(…) thin -> T`, with its effect after `thin` (`effectText`), and an applied type
(`appliedTy`) as `Tuple[A, B]`. An integer literal
read as a type (`literalTy`) is the literal, and the type of the hashers
(`hasherName`) `DefaultHasher`, those of any writer and any hasher (`writerName`,
`anyHasherName`) the parameters' types `Some[Writer]` and `Some[Hasher]`, and that of the calls that never return
(`neverName`) `Never`. A struct with origin parameters is written
with its origins (`heldName`). -/
def tyText : Ty → String
  | .num t => t.name
  | .bool => "Bool"
  | .str _ => "StringLiteral"
  | .string => "String"
  | .noneType | .unknown => "None"
  | .struct "Hasher[]" => "DefaultHasher"
  | .struct "Writer[]" => "Some[Writer]"
  | .struct "SomeHasher[]" => "Some[Hasher]"
  | .struct "Slice[]" => "Slice"
  | .struct "Never[]" => "Never"
  | .struct "NoneType[]" => "NoneType"
  | .struct "StaticString[]" => "StaticString"
  | .struct "StringSlice[]" => "StringSlice"
  | .struct "Codepoint[]" => "Codepoint"
  | .struct s => match heldParts s with
    | (s, []) => (s.dropPrefix? "$#").elim s (·.toString)
    | (s, os) => heldTypeText s (os.map fun (k, o) => originText k o)
  | .listIter (.struct "$text") (.view _) => "StringSpan[_]"
  | .listIter t (.view .inferred) => s!"Span[{insideText t (tyText t)}, _]"
  | .listIter t (.view .changing) => s!"Span[mut=True, {insideText t (tyText t)}, _]"
  | .listIter t (.view .reading) => s!"Span[mut=False, {insideText t (tyText t)}, _]"
  | .listIter (.struct "C text") (.pointer k o) => s!"CStringSpan[{originText k o}]"
  | .listIter (.struct "NoneType[]") (.pointer k o) =>
    (match k with
      | .changing => "Mut"
      | .reading => "Imm"
      | _ => "") ++ s!"OpaquePointer[{originText k o}]"
  | .listIter t (.pointer k o) =>
    (match k with
      | .changing => "MutPointer["
      | .reading => "ImmPointer["
      | _ => "Pointer[") ++ insideText t (tyText t) ++ ", " ++ originText k o ++ "]"
  | .listIter (.struct "$text") (.held k o) => "StringSpan[" ++ originText k o ++ "]"
  | .listIter t (.held k o) =>
    (match k with
      | .changing => "MutSpan["
      | .reading => "ImmSpan["
      | _ => "Span[") ++ insideText t (tyText t) ++ ", " ++ originText k o ++ "]"
  | .listIter t k => s!"_ListIter[{tyText t}, {repr k}]"
  | .list t => s!"List[{insideText t (tyText t)}]"
  | .array t n => s!"Array[{insideText t (tyText t)}, {n}]"
  | .fn ps r effect =>
    if let some g := appliedGeneric? r then
      if g.startsWith "." then fnParamsText none ps ++ g else
      if let some os := referencePlaces? g then "ref [" ++ ", ".intercalate (os.map originPartText) ++ "] " ++ fnParamsText none ps else
      if g == tupleOfTypes then "(" ++ fnParamsText none ps true ++ (if ps matches .cons _ _ _ .nil then ",)" else ")")
      else g ++ "[" ++ fnParamsText none ps true ++ "]" else
    "def(" ++ fnParamsText none ps ++ ") thin" ++ effectText effect ++ raisedText ps ++ " -> " ++ (if r == .noneType then "None" else tyText r)

/-- The parameters of a function type, separated by commas. Use `mut`
or `var` for those conventions and `imm` where omitting it would change
the meaning of the following parameter name or type. `before` is how the
parameter before them takes an argument, if there is one: a `*` stands before
the first that takes only its name, and a `/` after the last that takes only
its position, unless none of the list has a name (#1740). The type of the errors is
none of them (`raisedText`). With `inside`, they are the arguments in the brackets of a type (`insideText`). -/
def fnParamsText (before : Option ParamKind) (ps : FnParams) (inside : Bool := false) : String :=
  match ps with
  | .nil => ""
  | .cons x c t ps =>
    if x == some raisesName then "" else
    let p := typeFormal x
    let x := typeParamName? x
    let first := match x, t with
      | some n, _ | none, .struct n => n
      | _, _ => ""
    let conv := paramConvText c first
    let named := match x with
      | some x => bareName x ++ ": "
      | none => ""
    let default := (p.default.bind defaultText?).elim "" (" = " ++ ·)
    let star := if p.kind == .keyword && before != some .keyword && before != some .variadic then "*, " else ""
    let next := ps.formals.head?.map (·.kind)
    let slash := if p.kind == .positional && next != some .positional &&
      (x.isSome || ps.formals.head?.any fun q => q.kind != .keywords || q.name != "") then ", /" else ""
    let rest := match ps with
      | .nil | .cons (some "$raises") .. => ""
      | ps => ", " ++ fnParamsText (some p.kind) ps inside
    let many := match p.kind with
      | .variadic => if named == "" && (tyText t).startsWith "*" then "* " else "*"
      | .keywords => keywordsMark
      | _ => ""
    star ++ conv ++ many ++ named ++ (if inside then insideText t (tyText t) else tyText t) ++ default ++ slash ++ rest

/-- The type of the errors that a function type with the parameters `ps` names, after
`raises` and a space, if it names one. -/
def raisedText : FnParams → String
  | .nil => ""
  | .cons x _ t ps => if x == some raisesName then " " ++ tyText t else raisedText ps
end

/-- What a function says of its calls, with the type of its errors, if it is
written. -/
def raisingText : Raising → String
  | .error t => " raises " ++ tyText t
  | r => effectText r.effect

/-- The text `s` of a value where a bracket follows: `x^[0]` would be a `^` between
`x` and a list, so a transfer stands in parentheses. -/
def indexedText (s : String) : String := if s.endsWith "^" then "(" ++ s ++ ")" else s

/-- The name of the operation that `Atomic[T].m(…)` calls, whose method is named
`m`: the one that a program writes, marked when an ordering stands beside it
(`orderedForm`). -/
def operationName (m : Name) : Name :=
  let written (m : Name) : Name := if m.startsWith "$" then (m.drop 1).toString else m
  ((orderedForm? m).map (orderedForm <| written ·)).getD (written m)

/-- The callee of a call that makes a value of the type `t` of the values `es`: the type, but
`Index` where a value is converted as an argument of `Index(…)` is (`asIndexCall`). -/
def madeText (t : Ty) (es : List Expr) : String :=
  if es.any (match · with | .call f _ => f == asIndexCall | _ => false) then "Index" else tyText t

end MojoGrimoire.Print
