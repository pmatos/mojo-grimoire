import MojoGrimoire.Parse.Stmt
import MojoGrimoire.Core.Slice

/-! Printing types, places and expressions at their source precedence. -/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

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

mutual
/-- A type as Mojo writes it. `unknown` is a type that the program leaves
implicit: it is `None` as the argument of `List` or `Array`, where the
parser reads `None` so (`typeArgument`). A function type is written
`def(…) thin -> T`, with `raises` when it may raise. An integer literal
read as a type (`literalTy`) is the literal. -/
def tyText : Ty → String
  | .num t => t.name
  | .bool => "Bool"
  | .str _ => "StringLiteral"
  | .string => "String"
  | .noneType | .unknown => "None"
  | .struct s => (s.dropPrefix? "$#").elim s (·.toString)
  | .listIter t k => s!"_ListIter[{tyText t}, {repr k}]"
  | .list t => s!"List[{tyText t}]"
  | .array t n => s!"Array[{tyText t}, {n}]"
  | .fn ps r raises =>
    "def(" ++ fnParamsText ps ++ ") thin" ++ (if raises then " raises" else "") ++ " -> " ++ tyText r

/-- The parameters of a function type, separated by commas. Use `mut`
or `var` for those conventions and `imm` where omitting it would change
the meaning of the following parameter name or type. -/
def fnParamsText : FnParams → String
  | .nil => ""
  | .cons x c t ps =>
    let first := match x, t with
      | some n, _ | none, .struct n => n
      | _, _ => ""
    let conv := paramConvText c first
    let named := match x with
      | some x => x ++ ": "
      | none => ""
    let rest := match ps with
      | .nil => ""
      | ps => ", " ++ fnParamsText ps
    conv ++ named ++ tyText t ++ rest
end

/-- The text of a binary operator. -/
def binOpText : BinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .floorDiv => "//"
  | .mod => "%"
  | .div => "/"
  | .pow => "**"
  | .bitAnd => "&"
  | .bitOr => "|"
  | .bitXor => "^"
  | .shiftLeft => "<<"
  | .shiftRight => ">>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "=="
  | .ne => "!="
  | .and => "and"
  | .or => "or"

/-- The precedence of a binary operator, from 1 for `or`, the loosest, to 12
for `**`. `not` is 3, unary `-`, `+` and `~` are 11, and the postfix forms
are 13. -/
def binOpPrec : BinOp → Nat
  | .or => 1
  | .and => 2
  | .lt | .le | .gt | .ge | .eq | .ne => 4
  | .bitOr => 5
  | .bitXor => 6
  | .bitAnd => 7
  | .shiftLeft | .shiftRight => 8
  | .add | .sub => 9
  | .mul | .floorDiv | .mod | .div => 10
  | .pow => 12

/-- The precedences at which the left and the right operands of a binary
operator are read. Arithmetic, `and` and `or` associate to the left, so
their right operand binds tighter; a comparison does not chain, so both of
its operands bind tighter; `**` takes a postfix form and a unary operand. -/
def operandPrecs (op : BinOp) : Nat × Nat :=
  if op == .pow then (13, 11)
  else if binOpPrec op == 4 then (5, 5) else (binOpPrec op, binOpPrec op + 1)

/-- `s` in parentheses when `cond` holds. -/
def parenIf (cond : Bool) (s : String) : String :=
  if cond then "(" ++ s ++ ")" else s

/-- The text of an integer literal: a negative one is unary `-` applied to
its magnitude. -/
def intText (k : Int) : String :=
  if k < 0 then "-" ++ toString k.natAbs else toString k.natAbs

/-- The magnitude of the rational `q` as an operand of any operator: the
shortest decimal when that is its exact value, and otherwise the digits
and the power of ten of a decimal, or a quotient of integers, which is a
literal too. -/
def rationalText (q : Rat) : String :=
  let q := if q < 0 then -q else q
  if q == 0 then "0.0" else
  let x := ScalarFloat.ofLiteral .float64 (.finite q)
  let (digits, e) := x.shortest
  let e := e - (toString digits).length + 1
  if mkRat (digits * 10 ^ e.toNat) (10 ^ (-e).toNat) == q then x.render else
  let places := q.den.log2
  let n := q * 10 ^ places
  if n.den == 1 then s!"{n.num}e-{places}" else s!"({q.num} / {q.den})"

/-- The text of a float literal's number where the grammar reads an
expression of precedence `ctx`: one that no decimal writes is a division
by zero. -/
def literalText (ctx : Nat) : FloatNumber → String
  | .finite q => parenIf (q < 0 && ctx > 11) ((if q < 0 then "-" else "") ++ rationalText q)
  | .negativeZero => parenIf (ctx > 11) "-0.0"
  | .infinity _ | .nan => "(0.0 / 0.0)"

/-- The text of a number: a float literal's (`literalText`), and any other
as the conversion of a literal to its type. The infinities are members of
their type. -/
def numberText (ctx : Nat) (x : Number) : String :=
  let call (s : String) := x.ty.name ++ "(" ++ s ++ ")"
  match x with
  | .literal y => literalText ctx y
  | .float y => match y.value with
    | .infinity negative => x.ty.name ++ (if negative then ".min" else ".max")
    | .nan => call "0.0 / 0.0"
    | _ => call y.render
  | .special y => call (literalText 0 y.value)
  | _ => call (intText (x.toInt?.getD 0))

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

/-- The text between the brackets of a slice whose parts are `ps` and
whose written ones have the texts `args`. -/
def partTexts : List SlicePart → List String → List String
  | [], _ => []
  | .absent :: ps, args => "" :: partTexts ps args
  | _ :: ps, a :: args => a :: partTexts ps args
  | _ :: ps, [] => "" :: partTexts ps []

/-- The text of a call of the method `m` of the receiver `r` with arguments
of the texts `args`. A slice is written as one, and the value of an
assignment to one, which the program does not keep, as `None`. -/
def methodText (r : String) (m : Name) (args : List String) : String :=
  let slice (s : Slice) := r ++ "[" ++ ":".intercalate (partTexts s.parts args) ++ "]"
  match sliceOf m, storeOf m with
  | some s, _ => slice s
  | _, some s => slice s ++ " = None"
  | _, _ => r ++ "." ++ m ++ "(" ++ ", ".intercalate args ++ ")"

mutual
/-- The text of a place. `transferred p` is `p^`, which is a place only
when a field or a method follows it. -/
def placeText : Place → String
  | .var x => x
  | .field p f => placeText p ++ "." ++ f
  -- The written type is the whole subscript on a local collection
  -- name. A call or another index can follow this place (#232).
  | .index (.var "List") (.list t@(.list _) [])
  | .index (.var "Array") (.list t@(.array ..) []) => tyText t
  | .index p i => placeText p ++ "[" ++ exprText 0 i ++ "]"
  | .transferred p => placeText p ++ "^"
  | .deref _ e => exprText 13 e

/-- The text of an expression that stands where the grammar reads an
expression of precedence `ctx` or tighter: in parentheses when it binds
looser. `ctx` 0 is a position that any expression may fill, such as an
argument or an index. -/
def exprText (ctx : Nat) : Expr → String
  | .int k => parenIf (k < 0 && ctx > 11) (intText k)
  | .num x => numberText ctx x
  | .bool b => if b then "True" else "False"
  | .str s => stringText s
  | .place p => placeText p
  | .transfer p => parenIf (ctx > 0) (placeText p ++ "^")
  | .copy p => placeText p ++ ".copy()"
  | .call f args => f ++ "(" ++ argsText args ++ ")"
  | .method p m args => methodText (placeText p) m (argTexts args)
  | .unary .neg a => parenIf (ctx > 11) ("-" ++ exprText 11 a)
  | .unary .pos a => parenIf (ctx > 11) ("+" ++ exprText 11 a)
  | .unary .not a => parenIf (ctx > 3) ("not " ++ exprText 3 a)
  | .unary .truth a => exprText ctx a
  | .unary .invert a => parenIf (ctx > 11) ("~" ++ exprText 11 a)
  | .unary (.cast t) a => t.name ++ "(" ++ exprText 0 a ++ ")"
  | .binary op a b =>
    let (l, r) := operandPrecs op
    parenIf (ctx > binOpPrec op) (exprText l a ++ " " ++ binOpText op ++ " " ++ exprText r b)
  -- Before inference only a literal leaves the type unknown.
  | .list .unknown es => "[" ++ argsText es ++ "]"
  | .list t es => tyText t ++ "(" ++ argsText es ++ ")"
  | .listInit t args => "List[" ++ tyText t ++ "](" ++ argsText args ++ ")"
  | .withDrops e _ _ _ => exprText ctx e
  | .temp _ e => exprText ctx e
  | .funRef f => baseName f
  | .callValue _ c args => exprText 14 c ++ "(" ++ argsText args ++ ")"

/-- The texts of expressions separated by commas, each at any precedence. -/
def argsText : List Expr → String
  | [] => ""
  | [e] => exprText 0 e
  | e :: es => exprText 0 e ++ ", " ++ argsText es

/-- The text of each expression, at any precedence. -/
def argTexts : List Expr → List String
  | [] => []
  | e :: es => exprText 0 e :: argTexts es
end

/-- The text of an expression that stands on a line of its own. The
printer keeps parentheses around a leading `-` or `not`, and around a
string literal that would otherwise be a docstring. -/
def exprStmtText (e : Expr) : String :=
  let s := exprText 0 e
  parenIf (s.startsWith "-" || s.startsWith "not " || e matches .str _) s

end MojoGrimoire.Print
