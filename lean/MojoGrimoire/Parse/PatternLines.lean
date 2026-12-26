import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Core.Program
import MojoGrimoire.Parse.Lexer
import MojoGrimoire.Parse.Brackets

/-!
The lines of a program that need compile-time code where no word says so
(#1810): a `match` whose subject is a type, a member `.c` with no type
before it that is no case of an `enum`, and braces with names, `{x=1}`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether an operand may not end with the token `t`, so that a `.` after it
starts a member with no type before it. The `^` before a `.` is the one of a
transfer, never the operator. -/
def beforeMember : Tok → Bool
  | .sym s => ![")", "]", "}", ".", "@", "^"].contains s
  | .ident x => ["case", "return", "if", "else", "elif", "while", "and", "or", "not", "in"].contains x
  | .newline | .indent _ | .dedent => true
  | _ => false

/-- The line of the first `match` in the tokens whose subject starts with the
name of a type of the program `prog` or of the library, or of a type parameter, and
is no call of a method of it. -/
def typeSubjectLine (prog : Program) : List Token → Option Nat
  | ⟨.ident "match", _⟩ :: _ :: ⟨.sym ".", _⟩ :: _ :: ⟨.sym "(", _⟩ :: rest => typeSubjectLine prog rest
  | ⟨.ident "match", line⟩ :: ⟨.ident x, l⟩ :: rest =>
    if x == "Self" || preludeTypes.contains x || preludeGenerics.contains x || x == "List" || prog.structs.any (·.name == x) ||
      prog.generics.any (·.2.any (·.1 == x)) then some line
    else typeSubjectLine prog (⟨.ident x, l⟩ :: rest)
  | _ :: rest => typeSubjectLine prog rest
  | [] => none

/-- The line of the first member `.c` with no type before it that is not the name
of a case or of a member of `DType` and stands in no decorator. It is not called, or
with a named argument, or is a method that a type has by itself, as `.copy(x)` and `.__init__(3)` are. `before` is the token before the others, or the `@` of the decorator that
they are in. -/
def expectedMemberLine (prog : Program) (before : Tok) : List Token → Option Nat
  | ⟨.sym ".", line⟩ :: ⟨.ident c, l⟩ :: rest =>
    let called := rest.head?.any (·.tok == .sym "(")
    let spelled := c.startsWith "__" || c == "copy" || (closedBrackets 0 rest).any fun (args, _) => args.contains (.sym "=")
    if beforeMember before && (!called || spelled) && (NumTy.ofDType? c).isNone &&
      !prog.cases.any (·.cases.any (·.1 == c)) then some line
    else expectedMemberLine prog (if before == .sym "@" then before else .sym ".") (⟨.ident c, l⟩ :: rest)
  | t :: rest => expectedMemberLine prog (if before == .sym "@" && t.tok != .newline then before else t.tok) rest
  | [] => none

/-- The line of the first name with a `=` after it that stands in braces, as in
`{x=1}`, but for the `length` or `count` of an allocation. `inside` tells for each open bracket
whether it is a brace, the last first, and `before` is the token before the others. -/
def namedBracesLine (inside : List Bool) (before : Tok) : List Token → Option Nat
  | ⟨.ident x, line⟩ :: rest =>
    if inside.head? == some true && (before == .sym "{" || before == .sym ",") && x != "length" && x != "count" &&
      rest.head?.any (·.tok == .sym "=") then some line
    else namedBracesLine inside (.ident x) rest
  | ⟨.sym s, _⟩ :: rest =>
    let inside := if ["(", "[", "{"].contains s then (s == "{") :: inside
      else if [")", "]", "}"].contains s then inside.tail else inside
    namedBracesLine inside (.sym s) rest
  | t :: rest => namedBracesLine inside t.tok rest
  | [] => none

/-- Whether the braces that were opened before the tokens hold no keys: no `:` stands in them but in brackets of
its own. `depth` is the number of brackets that are open inside. -/
def holdNoKeys (depth : Nat) : List Token → Bool
  | ⟨.sym s, _⟩ :: rest =>
    if ["(", "[", "{"].contains s then holdNoKeys (depth + 1) rest
    else if [")", "]", "}"].contains s then depth == 0 || holdNoKeys (depth - 1) rest
    else (s != ":" || depth != 0) && holdNoKeys depth rest
  | _ :: rest => holdNoKeys depth rest
  | [] => false

/-- The line of the first braces that may be a value of a struct that the program `prog` declares, as in `f({1, 2})`:
they hold no keys, and stand where a value does and not after the parameters of a
function (#1917). They may be an `Optional` too, where the program names it. `before` is the token before the others. -/
def bareBracesLine (prog : Program) (before : Tok) (toks : List Token) : Option Nat :=
  if toks.any (·.tok == .ident "Optional") || prog.structs.any fun sd => !sd.trait && !isLibraryName sd.name
  then line before toks else none
where
  /-- `bareBracesLine` for a program that declares a struct. -/
  line (before : Tok) : List Token → Option Nat
    | t@⟨.sym "{", l⟩ :: rest =>
      let value := match before with
        | .sym s => ![")", "]"].contains s
        | .ident x => ["return", "in", "if", "else", "and", "or", "not"].contains x
        | _ => false
      if value && holdNoKeys 0 rest then some l else line t.tok rest
    | t :: rest => line t.tok rest
    | [] => none

end MojoGrimoire.Parse
