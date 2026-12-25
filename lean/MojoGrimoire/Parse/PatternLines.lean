import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Core.Program
import MojoGrimoire.Parse.Lexer

/-!
The lines of a program that need compile-time code where no word says so
(#1810): a `match` whose subject is a type, and a member `.c` with no type
before it that is no case of an `enum`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether an operand may not end with the token `t`, so that a `.` after it
starts a member with no type before it. -/
def beforeMember : Tok → Bool
  | .sym s => ![")", "]", "}", "."].contains s
  | .ident x => ["case", "return", "if", "else", "elif", "while", "and", "or", "not", "in"].contains x
  | .newline | .indent _ | .dedent => true
  | _ => false

/-- The line of the first `match` in the tokens whose subject starts with the
name of a type of the program `prog` or of the library, or of a type parameter. -/
def typeSubjectLine (prog : Program) : List Token → Option Nat
  | ⟨.ident "match", line⟩ :: ⟨.ident x, l⟩ :: rest =>
    if x == "Self" || preludeTypes.contains x || preludeGenerics.contains x || x == "List" || prog.structs.any (·.name == x) ||
      prog.generics.any (·.2.any (·.1 == x)) then some line
    else typeSubjectLine prog (⟨.ident x, l⟩ :: rest)
  | _ :: rest => typeSubjectLine prog rest
  | [] => none

/-- The line of the first member `.c` with no type before it that is not the name
of a case or of a member of `DType`, and is not
called. `before` is the token before the others. -/
def expectedMemberLine (prog : Program) (before : Tok) : List Token → Option Nat
  | ⟨.sym ".", line⟩ :: ⟨.ident c, l⟩ :: rest =>
    if beforeMember before && !(rest.head?.any (·.tok == .sym "(")) && (NumTy.ofDType? c).isNone &&
      !prog.cases.any (·.cases.any (·.1 == c)) then some line
    else expectedMemberLine prog (.sym ".") (⟨.ident c, l⟩ :: rest)
  | t :: rest => expectedMemberLine prog t.tok rest
  | [] => none

end MojoGrimoire.Parse
