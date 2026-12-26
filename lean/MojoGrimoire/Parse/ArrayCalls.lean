import MojoGrimoire.Parse.PatternLines
import MojoGrimoire.Core.ArrayParts
import MojoGrimoire.Core.Vector
import MojoGrimoire.Parse.ListCalls
import MojoGrimoire.Parse.Lexer

/-!
Calls of `repeat` and `concat`, which end an array and make a longer one (#2060).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether an argument in the brackets of a type of the library begins with `t` and
is worked out as an expression: a number below zero, or a literal that is no number. -/
def worksOut : Tok → Bool
  | .sym "-" | .ident "True" | .ident "False" | .str _ => true
  | _ => false

/-- Whether what `ts` begins with, the name `x` and what follows it, is a type of the library with an
argument that is worked out (`worksOut`) or, for an `IndexList`, the type of its numbers by
position, or the initializer of a static tuple by its name. -/
def worksOutArgument (x : Name) (ts : List Token) : Bool :=
  let (inner, rest) := (closedBrackets 0 ts).getD ([], [])
  let pairs := inner.zip (inner.drop 1)
  if x == "BitSet" || x == "IndexList" then
    pairs.head?.any (worksOut ·.2) || x == "IndexList" && pairs.contains (.sym ",", .ident "DType")
  else if x == "Array" || x == "StaticTuple" then
    pairs.any (fun (a, b) => a == .sym "," && worksOut b) ||
      x == "StaticTuple" && (rest.take 2).map (·.tok) == [.sym ".", .ident "__init__"]
  else false

/-- The line of the first call in the tokens of a method `repeat` with arguments in
brackets, of `Index` with a type, or of a type of the library whose arguments
need it (`worksOutArgument`). -/
def repeatLine : List Token → Option Nat
  | ⟨.sym ".", _⟩ :: ⟨.ident "repeat", line⟩ :: ⟨.sym "[", _⟩ :: _ => some line
  | ⟨.ident "Index", line⟩ :: ⟨.sym "[", _⟩ :: ⟨.ident "dtype", _⟩ :: _ => some line
  | ⟨.ident x, line⟩ :: ts => if worksOutArgument x ts then some line else repeatLine ts
  | _ :: rest => repeatLine rest
  | [] => none

/-- The line of the first braces with names (`namedBracesLine`), or else of the first call
that `repeatLine` finds. -/
def bracketsLine (toks : List Token) : Option Nat := namedBracesLine [] .newline toks <|> repeatLine toks

/-- The call `p.m(args)` of `repeat` or of `concat` on the array `p` of `n`
elements of the type `t`, on the inferred arguments. The array of a `concat` whose
length is not known, or whose argument is no array of the same elements, is a
call of the signature. -/
def TyEnv.arrayMethodCall (prog : Program) (env : TyEnv) (t : Ty) (n : Nat) (p : Place) (m : Name)
    (args : Thunk (List TypedArg)) : Option (Expr × Option Ty) :=
  let self : TypedArg := (match p with | .transferred q => .transfer q | .deref _ e => e | p => .place p, some (.array t n))
  if m == "repeat" then
    let why : Misbinding := if args.get.isEmpty then .missing m else .extra
    some (.call (misboundCallee why) (self.1 :: args.get.map (·.1)), none)
  else if let some k := repeatLength? m then
    let u := Ty.array t k
    some (env.listFunction prog "arrayRepeated" "repeat" (.array t n) [u] (copyingOf prog t != .none) u
      [(true, .array t n, self)])
  else do
    guard (concatLength m).isSome
    let [r] := args.get | none
    let k ← match untypedList r.1, r.2 with
      | some es, _ => some es.length
      | none, some (.array v k) => if v == t then some k else none
      | _, _ => none
    guard (n < unknownLength && k < unknownLength)
    let u := Ty.array t (n + k)
    env.listFunction prog "arrayJoined" "concat" (.array t n) [.array t k, u] true u
      [(true, .array t n, self), (true, .array t k, r)]

end MojoGrimoire.Parse
