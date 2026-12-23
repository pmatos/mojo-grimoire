import MojoGrimoire.Print.Comptime
import MojoGrimoire.Parse.Unpacking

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
    if let some c := constName? x then constText c {} t init else
    let annot := if t == .unknown then "" else ": " ++ tyText t
    "var " ++ x ++ annot ++ (init.map (" = " ++ exprText 0 ·)).getD ""
  | .refDecl x e => "ref " ++ x ++ " = " ++ exprText 0 e
  | .assign p e => placeText p ++ " = " ++ exprText 0 e
  | .expr (.call "$raise" []) => "raise"
  | .expr (.call "$ctassert" args) => "comptime assert " ++ argsText args
  | .expr (.call "$raise" [e]) => "raise " ++ exprText 0 e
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

/-- The text of the pattern that takes apart the hidden variable `h`, among
the statements `ms` of the whole pattern (`unpackInto`): the names or places
of its parts, with a comma after a single one, and each nested pattern in
parentheses, which `fuel` bounds. -/
def patternText (ms : List Stmt) : Nat → Name → String
  | 0, _ => ""
  | fuel + 1, h =>
    let parts := (partsOf h ms).map fun
      | .decl x _ _ => if isUnpacked x then "(" ++ patternText ms fuel x ++ ")" else x
      | .refDecl x _ => x
      | .assign p _ => placeText p
      | _ => "_"
    ", ".intercalate parts ++ (if parts.length == 1 then "," else "")

/-- The text of `var a, b: T = e`, `ref a, b = e` or `a, b = e`, whose
pattern is the statements `ms`. -/
def unpackText (ms : List Stmt) (h : Name) (t : Ty) (e : Expr) : String :=
  let bound := ms.filter fun s => !(match s with | .decl x .. => isUnpacked x | _ => false)
  (if bound.any (· matches .decl ..) then "var " else if bound.any (· matches .refDecl ..) then "ref " else "") ++
    patternText ms unpackDepth h ++ (if t == .unknown then "" else ": " ++ tyText t) ++ " = " ++ exprText 0 e

/-- The lines at the depth `d` of the statement `s` of a pattern, before the
statements `rest`, if it is one: those of the whole pattern stand on the
line of the tuple that it takes apart, or in the head of a `for`. -/
def patternLines (d : Nat) (s : Stmt) (rest : List Stmt) : Option (List String) :=
  match s with
  | .decl "$unpack" t (some e) => some (line d (unpackText (patternSplit rest).1 unpackName t e))
  | s => (stmtPart? s).map fun _ => []

mutual
/-- The lines of a statement at the depth `d`. An `else` block that holds
one `if` alone is written `elif`, as the parser reads it. -/
def stmtLines (d : Nat) : Stmt → List String
  | .ifElse (.call "$finally" []) [s@(.ifElse (.call "$try" []) _ _)] b =>
    stmtLines d s ++ line d "finally:" ++ blockLines (d + 1) b
  | .ifElse (.call "$finally" []) a b =>
    line d "try:" ++ blockLines (d + 1) a ++ line d "finally:" ++ blockLines (d + 1) b
  | .ifElse (.call "$try" []) a b =>
    let handler := match b with
      | .decl x _ (some (.call "$caught" [])) :: rest =>
        line d ("except " ++ x ++ ":") ++ blockLines (d + 1) rest
      | b => line d "except:" ++ blockLines (d + 1) b
    match a with
    | [.ifElse (.call "$success" []) body success] =>
      line d "try:" ++ blockLines (d + 1) body ++ handler ++
        line d "else:" ++ blockLines (d + 1) success
    | a => line d "try:" ++ blockLines (d + 1) a ++ handler
  | .ifElse (.call "$ctif" [c]) a b =>
    line d ("comptime if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines true d b
  | .ifElse c a b => line d ("if " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines false d b
  | .whileLoop (.call "$ctfor" [source]) (.decl x _ none :: body) =>
    line d ("comptime for " ++ x ++ " in " ++ exprText 0 source ++ ":") ++ blockLines (d + 1) body
  | .whileLoop c@(.call f [source]) (s@(.decl x _ none) :: body) =>
    match loopBinding? f with
    | some b =>
      -- A suite of skipped string literals has no statements, unlike `pass`.
      let (ms, own) := if isUnpacked x then patternSplit body else ([], body)
      let x := if isUnpacked x then patternText ms unpackDepth x else x
      line d ("for " ++ b.keyword ++ x ++ " in " ++ exprText 0 source ++ ":") ++
        (if own.isEmpty then line (d + 1) "\"\"" else blockLines (d + 1) body)
    | none => line d ("while " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) (s :: body)
  | .whileLoop c body => line d ("while " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) body
  | s => line d (simpleText s)

/-- The lines of the `else` block `b` of an `if` at the depth `d`: none
when it is empty, and an `elif` when it holds one `if` alone, a `comptime
if` as the `if` before it when `ct` holds. -/
def elseLines (ct : Bool) (d : Nat) : List Stmt → List String
  | [] => []
  | [s@(.ifElse (.call "$try" []) _ _)] | [s@(.ifElse (.call "$finally" []) _ _)] =>
    line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse (.call "$ctif" [c]) a b)] =>
    if ct then line d ("elif " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines ct d b
    else line d "else:" ++ stmtLines (d + 1) s
  | [s@(.ifElse c a b)] =>
    if ct then line d "else:" ++ stmtLines (d + 1) s
    else line d ("elif " ++ exprText 0 c ++ ":") ++ blockLines (d + 1) a ++ elseLines ct d b
  | b => line d "else:" ++ blockLines (d + 1) b

/-- The lines of a block at the depth `d`. An empty block, which no program
writes, is `pass`. -/
def blockLines (d : Nat) : List Stmt → List String
  | [] => line d "pass"
  | s :: rest => stmtsLines d (s :: rest)

/-- The lines of the statements `ss` at the depth `d`. -/
def stmtsLines (d : Nat) : List Stmt → List String
  | [] => []
  | s :: rest => (patternLines d s rest).getD (stmtLines d s) ++ stmtsLines d rest
end

/-- The text of a parameter. A `read` parameter named `imm`, `mut`, `out`,
`deinit` or `read` is written with `imm` to distinguish its name
from a convention (including the removed `read`). A missing annotation on a later method parameter
stays absent so that it remains an invalid type. -/
def paramText (p : Param) : String :=
  paramConvText p.conv p.name ++ p.name ++ (if p.ty == .unknown then "" else ": " ++ tyText p.ty)

/-- The text of the result of a function: `-> ref [o₁, …] T` for one that
returns a reference, `-> Span[T, origin_of(o₁, …)]` for one that returns a
view, nothing for one that returns `None`, and `-> T` otherwise. -/
def resultText (fd : FunDecl) : String :=
  match fd.origin, fd.result with
  | some os, .listIter t (.view _) =>
    " -> Span[" ++ tyText t ++ ", origin_of(" ++ ", ".intercalate (os.map (· ++ "[0]")) ++ ")]"
  | some os, _ => " -> ref [" ++ ", ".intercalate (os.map fun o =>
      if fd.params.any fun p => p.name == o && (p.ty matches .listIter _ (.view _)) then o ++ ".origin" else o) ++ "] " ++ tyText fd.result
  | none, _ => if fd.result == .noneType then "" else " -> " ++ tyText fd.result

/-- The lines of a function at the depth `d`, with its parameters in brackets
and its claims, `sig`, and the default values and the markers of its
parameters, which `extras` holds. A copy or a move initializer is an
`__init__` whose parameter after `out self` is keyword-only, after `*`
(`copyInitName`). -/
def funLines (d : Nat) (fd : FunDecl) (sig : CtSig := {})
    (extras : List (Name × Expr) × Markers := ([], {})) : List String :=
  let (ds, m) := extras
  let special := fd.name == copyInitName || fd.name == moveInitName
  let name := if special then "__init__" else fd.name
  let star := if special then some 1 else m.star
  let ps := fd.params.zipIdx.flatMap fun (p, i) =>
    (if star == some i then ["*"] else []) ++
      [paramText p ++ ((ds.lookup p.name).elim "" (" = " ++ exprText 0 ·))] ++
      (if m.slash == some (i + 1) then ["/"] else [])
  let sig := { sig with params := originParams fd ++ sig.params }
  line d ("def " ++ name ++ bracketsText sig ++ "(" ++ ", ".intercalate ps ++ ")" ++
    (if fd.raises then " raises" else "") ++ resultText fd ++ claimsText sig ++ ":") ++ blockLines (d + 1) fd.body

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

/-- The default values and the markers of the parameters of the declaration
of `prog` that the name `key` stands for, the `i`th of its name. -/
def paramExtras (prog : Program) (key : Name) (i : Nat) : List (Name × Expr) × Markers :=
  let key := overloadName key i
  ((prog.defaults.lookup key).getD [], (prog.markers.lookup key).getD {})

/-- The number of the declarations `ds` before the `i`th that have the name
of the `i`th. -/
def earlierNamed (ds : List FunDecl) (i : Nat) : Nat :=
  (ds.take i).countP fun fd => some fd.name == ds[i]?.map (·.name)

/-- The lines of a member of the struct `sd`. Its `__init__` comes after
the ones it replaces, so that the parser keeps it, and its destructor
prints each declaration it makes, `__deinit__` or `__del__`, or else
`__deinit__(deinit self)` with the body it records. A
method has the signature that the program `prog` records for it
(`signatureOf`), a static method follows `@staticmethod`, an initializer
that is a conversion `@implicit`, and the
parameters have the default values and the markers that `prog` records
(`paramExtras`). -/
def memberLines (prog : Program) (sd : StructDecl) : Member → List String
  | .field i => match sd.fields[i]? with
    | some (f, t) => line 1 ("var " ++ f ++ ": " ++ tyText t)
    | none => []
  | .init => (sd.earlierInits ++ sd.init.toList).zipIdx.flatMap fun (fd, i) =>
      (if sd.implicitInits.contains i then line 1 "@implicit" else []) ++
        funLines 1 fd (signatureOf prog (signatureKey sd.name "__init__" i))
          (paramExtras prog (sd.name ++ ".__init__") i)
  | .deinit => match sd.deinit with
    | some body =>
      let decls := if sd.deinitDecls.isEmpty then [deinitDecl sd.name body] else sd.deinitDecls
      decls.flatMap (funLines 1)
    | none => []
  | .method i => match sd.methods[i]? with
    | some fd =>
      let earlier := earlierNamed sd.methods i
      let sig := signatureOf prog (signatureKey sd.name fd.name earlier)
      let ds := paramExtras prog (sd.name ++ "." ++ fd.name) earlier
      (if sd.statics.contains fd.name then line 1 "@staticmethod" else []) ++
      if sd.trait && sd.required.contains fd.name then
        (funLines 1 fd sig ds).take 1 ++ line 2 "..."
      else funLines 1 fd sig ds
    | none => []

/-- The lines of the struct `sd`, its members in the order `ms`, or of the
trait it stands for. One with no members holds `pass`. -/
def structLines (prog : Program) (sd : StructDecl) (ms : List Member) : List String :=
  let sig := signatureOf prog sd.name
  let implicit := sd.implicitInits.contains (sd.earlierInits.length + sd.init.toList.length)
  let header := (if implicit then ["@fieldwise_init(\"implicit\")"]
      else if sd.fieldwiseInit then ["@fieldwise_init"] else []) ++
    [(if sd.trait then "trait " else "struct ") ++ sd.name ++ bracketsText sig ++
      (if sd.trait && !sd.conformances.isEmpty then "(" ++ ", ".intercalate sd.conformances ++ ")"
       else if sd.trait then "" else conformanceText sd) ++ claimsText sig ++ ":"]
  let consts (k : Nat) := (constTexts prog sd.name k ms.length).flatMap (line 1)
  let body := (ms.zipIdx.flatMap fun (m, k) => consts k ++ memberLines prog sd m) ++ consts ms.length
  header ++ (if body.isEmpty then line 1 "pass" else body)

/-- The import that the program `prog` needs: that of `Hasher`, when one of
its functions or methods takes a hasher. -/
def importLines (prog : Program) : List String :=
  let funs := prog.funs ++ prog.structs.flatMap (·.methods)
  if funs.any (·.params.any (·.ty == .struct hasherName)) then ["from std.hash import Hasher"] else []

/-- The text of a program: its import, if it needs one, and its declarations
in the order of `Program.declOrder`, a blank line between two, and a line break at the
end. A constant stands where the program records it. -/
def _root_.MojoGrimoire.Core.Program.print (prog : Program) : String :=
  let text : Decl → List String
    | .func i => (prog.funs[i]?).toList.flatMap fun fd =>
      let earlier := earlierNamed prog.funs i
      funLines 0 fd (signatureOf prog (signatureKey none fd.name earlier)) (paramExtras prog fd.name earlier)
    | .struct i ms => (prog.structs[i]?).toList.flatMap (structLines prog · ms)
  let order := prog.declOrder
  let decls := (order.zipIdx.flatMap fun (d, k) => (constTexts prog none k order.length).map (line 0) ++ [text d]) ++
    (constTexts prog none order.length order.length).map (line 0)
  "\n\n".intercalate (importLines prog ++ decls.map ("\n".intercalate ·)) ++ "\n"

mutual
/-- Whether a place holds no construct that only elaboration inserts. -/
def placePrintable : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => placePrintable p
  | .index p i => placePrintable p && exprPrintable i
  | .deref _ e => exprPrintable e

/-- Whether an expression holds no construct that only elaboration
inserts, `withDrops` or `temp`. -/
def exprPrintable : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ => true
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
