import MojoGrimoire.Parse.Stmt
import MojoGrimoire.Core.Slice

/-!
The printer: from a program of the core calculus, as the parser reads it,
back to the text of a `.mojo` file (#499). Generated programs are values of
`Program`; the printer writes them out so that the compiler can run them.

Its domain is the programs that `MojoGrimoire.Parse.parseRaw` gives, before
inference and elaboration. On every program of that domain the round trip
holds: `parseRaw (Program.print p)` reads `p` back, up to the destructor
declarations that a program built by hand leaves implicit, which the
printed text fills in with the canonical ones (`roundTrips`). The build
checks it on every program of `tests/` that the parser reads
(`MojoGrimoireSuite`) and on every generated program. Outside the domain
lie:

- the constructs that only elaboration inserts, `withDrops`, `temp`, `drop`
  and `dropIfPresent` (`Program.printable` says a program has none), and
  those that only inference makes: the operator `truth`, a callee of a
  struct's method (`methodCallee`), and the hidden types of `hiddenTy`.
  The printer writes `withDrops` and `temp` as the expression they hold,
  and `drop p` and `dropIfPresent p` as a `pass` that names them in a
  comment, so that an elaborated program still prints, but none parses back;
- forms the parser never builds, such as `-` applied to an integer literal
  (the parser reads `-1` as the literal), an empty block,
  a name that is a keyword, the type
  `String`, an order of declarations that does not number each kind in
  the order of the text (`Program.order`), or a `TrivialRegisterPassable`
  struct that is not implicitly copyable.

The printer puts parentheses only where the grammar needs them, by the
precedence of `MojoGrimoire.Parse.expr`, loosest first: `or`, `and`, `not`,
comparisons, which do not chain, `+` and `-`, `*`, `//` and `%`,
unary `-` and `~`, and the postfix forms. An operator’s operand `p^` is
parenthesized, since `p^` before an operand is XOR. A statement that
begins with `-` or `not` is parenthesized too, as is a string literal
which on a line of its own would be a docstring. String literals use
double quotes with backslashes before embedded double quotes and
backslashes, and escapes for line breaks and other control characters
(#1009).
-/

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
private def paramConvText (c : Conv) (first : Name) : String :=
  if c == .read && ["imm", "mut", "out", "deinit", "read"].contains first then "imm "
  else convText c

mutual
/-- A type as Mojo writes it. `unknown` is a type that the program leaves
implicit: it is `None` as the argument of `List` or `Array`, where the
parser reads `None` so (`typeArgument`). A function type is written
`def(…) thin -> T`, with `raises` when it may raise. -/
def tyText : Ty → String
  | .int => "Int"
  | .bool => "Bool"
  | .str => "String"
  | .noneType | .unknown => "None"
  | .struct s => s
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
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "=="
  | .ne => "!="
  | .and => "and"
  | .or => "or"

/-- The precedence of a binary operator, from 1 for `or`, the loosest, to 6
for `*`, `//` and `%`. `not` is 3, unary `-` and `~` are 7, and the postfix forms
are 8. -/
def binOpPrec : BinOp → Nat
  | .or => 1
  | .and => 2
  | .lt | .le | .gt | .ge | .eq | .ne => 4
  | .add | .sub => 5
  | .mul | .floorDiv | .mod => 6

/-- The precedences at which the left and the right operands of a binary
operator are read. Arithmetic, `and` and `or` associate to the left, so
their right operand binds tighter; a comparison does not chain, so both of
its operands are sums. -/
def operandPrecs (op : BinOp) : Nat × Nat :=
  if binOpPrec op == 4 then (5, 5) else (binOpPrec op, binOpPrec op + 1)

/-- `s` in parentheses when `cond` holds. -/
def parenIf (cond : Bool) (s : String) : String :=
  if cond then "(" ++ s ++ ")" else s

/-- The text of an integer literal: a negative one is unary `-` applied to
its magnitude. -/
def intText (k : Int) : String :=
  if k < 0 then "-" ++ toString k.natAbs else toString k.natAbs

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
  | .index p i => placeText p ++ "[" ++ exprText 0 i ++ "]"
  | .transferred p => placeText p ++ "^"

/-- The text of an expression that stands where the grammar reads an
expression of precedence `ctx` or tighter: in parentheses when it binds
looser. `ctx` 0 is a position that any expression may fill, such as an
argument or an index. -/
def exprText (ctx : Nat) : Expr → String
  | .int k => parenIf (k < 0 && ctx > 7) (intText k)
  | .bool b => if b then "True" else "False"
  | .str s => stringText s
  | .place p => placeText p
  | .transfer p => parenIf (ctx > 0) (placeText p ++ "^")
  | .copy p => placeText p ++ ".copy()"
  | .call f args => f ++ "(" ++ argsText args ++ ")"
  | .method p m args => methodText (placeText p) m (argTexts args)
  | .unary .neg a => parenIf (ctx > 7) ("-" ++ exprText 7 a)
  | .unary .not a => parenIf (ctx > 3) ("not " ++ exprText 3 a)
  | .unary .truth a => exprText ctx a
  | .unary .invert a => parenIf (ctx > 7) ("~" ++ exprText 7 a)
  | .binary op a b =>
    let (l, r) := operandPrecs op
    parenIf (ctx > binOpPrec op) (exprText l a ++ " " ++ binOpText op ++ " " ++ exprText r b)
  -- Before inference only a literal leaves the type unknown. Keep the
  -- brackets and arguments of a shadowed List or Array application (#232).
  | .list .unknown es => "[" ++ argsText es ++ "]"
  | .list t es => tyText t ++ "(" ++ argsText es ++ ")"
  | .listInit t args => "List[" ++ tyText t ++ "](" ++ argsText args ++ ")"
  | .withDrops e _ _ _ => exprText ctx e
  | .temp _ e => exprText ctx e
  | .funRef f => baseName f
  | .callValue _ c args => exprText 10 c ++ "(" ++ argsText args ++ ")"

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

/-- The text of an augmented assignment that the parser reads as a call of
the callee `+=`, `-=` or `*=` (`augCallee`), if `f` is one. -/
def augText (f : Name) : Option String :=
  if augOps.any (·.1 == f) then some f else none

/-- The indentation of a line at the depth `d`, four spaces a level. -/
def indent (d : Nat) : String := "".pushn ' ' (4 * d)

/-- A line at the depth `d`. -/
def line (d : Nat) (s : String) : List String := [indent d ++ s]

/-- The text of a simple statement, one that holds no block. -/
def simpleText : Stmt → String
  | .pass => "pass"
  | .decl x t init =>
    let annot := if t == .unknown then "" else ": " ++ tyText t
    "var " ++ x ++ annot ++ (init.map (" = " ++ exprText 0 ·)).getD ""
  | .refDecl x e => "ref " ++ x ++ " = " ++ exprText 0 e
  | .assign p e => placeText p ++ " = " ++ exprText 0 e
  | .expr (.call f [.place p, e]) => match augText f with
    | some op => placeText p ++ " " ++ op ++ " " ++ exprText 0 e
    | none => exprStmtText (.call f [.place p, e])
  | .expr e => exprStmtText e
  | .discard e => "_ = " ++ exprText 0 e
  | .print args => "print(" ++ argsText args ++ ")"
  | .ret none => "return"
  | .ret (some e) => "return " ++ exprText 0 e
  | .loopExit k => k.keyword
  | .drop p => "pass  # drop " ++ placeText p
  | .dropIfPresent p => "pass  # drop if present " ++ placeText p
  | .ifElse .. | .whileLoop .. => "pass"

mutual
/-- The lines of a statement at the depth `d`. An `else` block that holds
one `if` alone is written `elif`, as the parser reads it. -/
def stmtLines (d : Nat) : Stmt → List String
  | .ifElse c a b => line d ("if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines d b
  | .whileLoop (.call forHeader [source]) (.decl x _ none :: body) =>
    -- A suite of skipped string literals has no statements, unlike `pass`.
    line d ("for " ++ x ++ " in " ++ exprText 0 source ++ ":") ++
      (if body.isEmpty then line (d + 1) "\"\"" else blockLines (d + 1) body)
  | .whileLoop c body => line d ("while " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) body
  | s => line d (simpleText s)

/-- The lines of the `else` block `b` of an `if` at the depth `d`: none
when it is empty, and an `elif` when it holds one `if` alone. -/
def elseLines (d : Nat) : List Stmt → List String
  | [] => []
  | [.ifElse c a b] => line d ("elif " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines d b
  | b => line d "else:" ++ blockLines (d + 1) b

/-- The lines of a block at the depth `d`. An empty block, which no program
writes, is `pass`. -/
def blockLines (d : Nat) : List Stmt → List String
  | [] => line d "pass"
  | s :: rest => stmtsLines d (s :: rest)

/-- The lines of the statements `ss` at the depth `d`. -/
def stmtsLines (d : Nat) : List Stmt → List String
  | [] => []
  | s :: rest => stmtLines d s ++ stmtsLines d rest
end

/-- The text of a parameter. A `read` parameter named `imm`, `mut`, `out`,
`deinit` or `read` is written with `imm` to distinguish its name
from a convention (including the removed `read`). A missing annotation on a later method parameter
stays absent so that it remains an invalid type. -/
def paramText (p : Param) : String :=
  paramConvText p.conv p.name ++ p.name ++ (if p.ty == .unknown then "" else ": " ++ tyText p.ty)

/-- The text of the result of a function: `-> ref [o₁, …] T` for one that
returns a reference, nothing for one that returns `None`, and `-> T`
otherwise. -/
def resultText (fd : FunDecl) : String :=
  match fd.origin with
  | some os => " -> ref [" ++ ", ".intercalate os ++ "] " ++ tyText fd.result
  | none => if fd.result == .noneType then "" else " -> " ++ tyText fd.result

/-- The lines of a function at the depth `d`. -/
def funLines (d : Nat) (fd : FunDecl) : List String :=
  line d ("def " ++ fd.name ++ "(" ++ ", ".intercalate (fd.params.map paramText) ++ ")" ++
    (if fd.raises then " raises" else "") ++ resultText fd ++ ":") ++ blockLines (d + 1) fd.body

/-- The conformances of a struct that give how its values are copied. -/
def copyingText : Copying → String
  | .none => ""
  | .explicit => "(Copyable)"
  | .implicit => "(ImplicitlyCopyable)"

/-- The conformances of the struct `sd`: the traits it declares, in their
order, or, for a struct that records none, the one its copying and
`TrivialRegisterPassable` give. -/
def conformanceText (sd : StructDecl) : String :=
  if !sd.conformances.isEmpty then "(" ++ ", ".intercalate sd.conformances ++ ")"
  else if sd.registerPassable then "(TrivialRegisterPassable)" else copyingText sd.copying

/-- The lines of a member of the struct `sd`. Its `__init__` comes after
the ones it replaces, so that the parser keeps it, and its destructor
prints each declaration it makes, `__deinit__` or `__del__`, or else
`__deinit__(deinit self)` with the body it records. -/
def memberLines (sd : StructDecl) : Member → List String
  | .field i => match sd.fields[i]? with
    | some (f, t) => line 1 ("var " ++ f ++ ": " ++ tyText t)
    | none => []
  | .init => (sd.replacedInits.filter (fun fd => fd.name == "__init__") ++
      sd.init.toList).flatMap (funLines 1)
  | .deinit => match sd.deinit with
    | some body =>
      let decls := if sd.deinitDecls.isEmpty then [deinitDecl sd.name body] else sd.deinitDecls
      decls.flatMap (funLines 1)
    | none => []
  | .method i => (sd.methods[i]?.map (funLines 1)).getD []

/-- The lines of the struct `sd`, its members in the order `ms`. A struct
with no members holds `pass`. -/
def structLines (sd : StructDecl) (ms : List Member) : List String :=
  let header := (if sd.fieldwiseInit then ["@fieldwise_init"] else []) ++
    ["struct " ++ sd.name ++ conformanceText sd ++ ":"]
  let body := ms.flatMap (memberLines sd)
  header ++ (if body.isEmpty then line 1 "pass" else body)

/-- The text of a program, its declarations in the order of
`Program.declOrder`, a blank line between two, and a line break at the
end. -/
def _root_.MojoGrimoire.Core.Program.print (prog : Program) : String :=
  let decls := prog.declOrder.filterMap fun
    | .func i => prog.funs[i]?.map (funLines 0)
    | .struct i ms => prog.structs[i]?.map (structLines · ms)
  "\n\n".intercalate (decls.map ("\n".intercalate ·)) ++ "\n"

mutual
/-- Whether a place holds no construct that only elaboration inserts. -/
def placePrintable : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => placePrintable p
  | .index p i => placePrintable p && exprPrintable i

/-- Whether an expression holds no construct that only elaboration
inserts, `withDrops` or `temp`. -/
def exprPrintable : Expr → Bool
  | .int _ | .bool _ | .str _ => true
  | .place p | .transfer p | .copy p => placePrintable p
  | .call _ args | .list _ args | .listInit _ args => argsPrintable args
  | .method p _ args => placePrintable p && argsPrintable args
  | .unary _ a => exprPrintable a
  | .binary _ a b => exprPrintable a && exprPrintable b
  | .funRef _ => true
  | .callValue _ c args => exprPrintable c && argsPrintable args
  | .withDrops .. | .temp .. => false

/-- Whether expressions hold no construct that only elaboration inserts. -/
def argsPrintable : List Expr → Bool
  | [] => true
  | e :: es => exprPrintable e && argsPrintable es
end

mutual
/-- Whether a statement holds no construct that only elaboration inserts,
`drop` or `dropIfPresent`. -/
def stmtPrintable : Stmt → Bool
  | .pass => true
  | .decl _ _ init => init.all exprPrintable
  | .refDecl _ e | .expr e | .discard e | .ret (some e) => exprPrintable e
  | .assign p e => placePrintable p && exprPrintable e
  | .print args => argsPrintable args
  | .ifElse c a b => exprPrintable c && blockPrintable a && blockPrintable b
  | .whileLoop c body => exprPrintable c && blockPrintable body
  | .ret none | .loopExit _ => true
  | .drop _ | .dropIfPresent _ => false

/-- Whether statements hold no construct that only elaboration inserts. -/
def blockPrintable : List Stmt → Bool
  | [] => true
  | s :: rest => stmtPrintable s && blockPrintable rest
end

/-- Whether a function holds no construct that only elaboration inserts. -/
def FunDecl.printable (fd : FunDecl) : Bool := blockPrintable fd.body

/-- Whether a program holds no construct that only elaboration inserts:
the precondition of the printer, with the others its doc lists. -/
def _root_.MojoGrimoire.Core.Program.printable (prog : Program) : Bool :=
  prog.funs.all FunDecl.printable &&
  prog.structs.all fun sd =>
    (sd.init.toList ++ sd.replacedInits ++ sd.methods).all FunDecl.printable &&
    sd.deinit.all blockPrintable

/-- A struct with a destructor body and no recorded declaration gets the
canonical one, `__deinit__(deinit self)`, which is the text its printer
writes and its parser reads back. A parsed struct records every
declaration; a program built by hand leaves them empty. -/
def _root_.MojoGrimoire.Core.StructDecl.canonicalDeinitDecls (sd : StructDecl) : StructDecl :=
  match sd.deinit with
  | some body => if sd.deinitDecls.isEmpty then
      { sd with replacedInits := sd.replacedInits ++ [deinitDecl sd.name body] } else sd
  | none => sd

/-- The program with each struct's destructor declarations filled in
(`StructDecl.canonicalDeinitDecls`), which tells two programs apart up to
those they leave implicit. -/
def _root_.MojoGrimoire.Core.Program.canonicalDeinitDecls (prog : Program) : Program :=
  { prog with structs := prog.structs.map StructDecl.canonicalDeinitDecls }

/-- Whether the program `prog` comes back from its text: the parser reads
`prog.print` as `prog` itself, up to the destructor declarations a program
it is built by hand leaves implicit. -/
def _root_.MojoGrimoire.Core.Program.roundTrips (prog : Program) : Bool :=
  match parseRaw prog.print with
  | .ok prog' => prog'.canonicalDeinitDecls == prog.canonicalDeinitDecls
  | .error _ => false

end MojoGrimoire.Print
