/-!
The names, types, argument conventions and operators of the core calculus,
the subset of Mojo that Phase 1 models: structs and their methods, the
argument conventions, moves and copies, control flow, `Int`, lists and
arrays (`docs/decisions/process.md`). They are the leaves of the abstract syntax,
which the next sections build from them.

The core calculus is designed in this project's own terms
(ADR-2026-11-15-1908); Mojo's own spelling of each construct is given beside
it.
-/

namespace MojoGrimoire.Core

/-- A name: of a variable, a field, a function, a method or a struct. -/
abbrev Name := String

/-- The first character of an ordinary identifier is a letter or underscore. -/
def Name.isStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- The remaining characters of an identifier may also be digits. -/
def Name.isContinue (c : Char) : Bool := c.isAlphanum || c == '_'

/-- Whether a name can be written as an ordinary source identifier. -/
def Name.isIdentifier (n : Name) : Bool := match n.toList with
  | [] => false
  | c :: cs => isStart c && cs.all isContinue

/-- The identifier token built by taking the maximal run accepted by the
lexical rules has the ordinary source spelling. -/
theorem Name.scanned_isIdentifier (c : Char) (cs : List Char) (first : isStart c = true) :
    isIdentifier (String.ofList ((c :: cs).takeWhile isContinue)) = true := by
  have cont : isContinue c = true := by
    simp only [isStart,Bool.or_eq_true] at first
    rcases first with alpha | underline
    · simp [isContinue,Char.isAlphanum,alpha]
    · simp [isContinue,underline]
  simp only [List.takeWhile_cons, cont, ite_true, isIdentifier, String.toList_ofList,
    first, Bool.true_and, List.all_takeWhile]

/-- The internal name of the `i`th declaration of the overloaded name
`base`, in the order the program declares them: the first keeps `base`. -/
def overloadName (base : Name) (i : Nat) : Name :=
  if i == 0 then base else base ++ "$" ++ toString i

/-- The name the declaration with the internal name `n` was written with:
`n` without the index of an overloaded declaration (`overloadName`), and
`n` itself for a name that has no index. A call's name that no overload
fits, or more than one (`noMatchName`, `ambiguousName`), keeps the last
two characters, which are no digit. -/
def baseName (n : Name) : Name :=
  match n.toList.reverse.dropWhile Char.isDigit with
  | '$' :: rest => if rest.isEmpty then n else String.ofList rest.reverse
  | _ => n

/-- The name of a call of the name `base` that fits no overload. -/
def noMatchName (base : Name) : Name := base ++ "$?"

/-- The name of a call of the name `base` that fits more than one
overload. -/
def ambiguousName (base : Name) : Name := base ++ "$!"

/-- Whether `n` is the name of a call that fits no overload
(`noMatchName`). -/
def isNoMatchName (n : Name) : Bool := n.endsWith "$?"

/-- Whether `n` is the name of a call that fits more than one overload
(`ambiguousName`). -/
def isAmbiguousName (n : Name) : Bool := n.endsWith "$!"

/-- The name a call of `n` was written with, which `n` marks as fitting no
overload or more than one (`noMatchName`, `ambiguousName`). -/
def markedBaseName (n : Name) : Name := String.ofList (n.toList.dropLast.dropLast)

/-- Loop-exit keywords, reserved even before the subset gives them a control-flow rule. -/
def Name.loopExits : List Name := ["break", "continue"]

/-- Keywords that the source grammar excludes at an ordinary binding. -/
def Name.keywords : List Name :=
  ["def", "fn", "struct", "var", "ref", "if", "elif", "else", "while", "return", "pass",
   "and", "or", "not", "True", "False", "out", "mut", "deinit", "raises"] ++ loopExits

/-- The non-keyword identifier token required after `struct`. -/
def Name.isStructName (n : Name) : Bool := isIdentifier n && !keywords.contains n

/-- The types of the core calculus. `str` is the type of string literals,
which may only be printed, and `noneType` the type of a call that returns
nothing, Mojo's `None`. `list t` is Mojo's `List[t]`, whose length may
change, and `array t n` is Mojo's `Array[t, n]`, which holds exactly `n`
elements. `unknown` is no Mojo type: it stands for a type that the parser
leaves for inference, and stays where inference finds none (#131). -/
inductive Ty where
  | int
  | bool
  | str
  | noneType
  | struct (name : Name)
  | list (elem : Ty)
  | array (elem : Ty) (size : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- The type written as the name `x` where a variable of that name is in
scope, which hides the type there (#193): a struct that no program
declares, since no name of a program holds `$`. The checker rejects it as
`valueAsType`. -/
def hiddenTy (x : Name) : Ty := .struct ("$" ++ x)

/-- The name that a variable hides in the type `t`, itself or through its
lists and arrays (`hiddenTy`). -/
def Ty.hidden : Ty → Option Name
  | .struct s => if s.startsWith "$" then some (s.drop 1).toString else none
  | .list t | .array t _ => t.hidden
  | _ => none

/-- Whether Mojo uses a value of type `t` by value where it would otherwise
use its location: an `Int`, a `Bool` or `None`, which Mojo copies when it
is passed to a `read` parameter, and does not move with `^` (#131). -/
def Ty.byValue : Ty → Bool
  | .int | .bool | .noneType => true
  | _ => false

/-- The argument conventions. `read` is the default, which Mojo writes with no
keyword; `mutable` is Mojo's `mut`, and `owned` is Mojo's `var`. `out` is
only the convention of `self` in `__init__`, and `deinit` only that of
`self` in `__deinit__`. -/
inductive Conv where
  | read
  | mutable
  | owned
  | ref
  | out
  | deinit
  deriving DecidableEq, Repr

/-- The unary operators: `-e` on `Int`, and `not e` on a `Bool`, an `Int`
or a list. `truth e` is the test of an `Int` or a list by its
`__bool__`, Mojo's `e.__bool__()`, which only inference inserts, for an
operand of `and` or `or` beside one of another type and for the
condition of an `if` or a loop (#187). -/
inductive UnOp where
  | neg
  | not
  | truth
  /-- The inversion of a struct test's result, which inference makes for
  `not` on a struct whose `__bool__` gives no `Bool` (#420). The parser
  never reads it. -/
  | invert
  deriving DecidableEq, Repr

/-- The binary operators. `floorDiv` is Mojo's `//`. `and` and `or`
short-circuit, as in Mojo: the right operand is evaluated only when the left
one does not decide the result. -/
inductive BinOp where
  | add
  | sub
  | mul
  | floorDiv
  | mod
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  | and
  | or
  deriving DecidableEq, Repr

/-- The comparison that a method name calls, for the six methods that a
sequence compares with: `__lt__`, `__le__`, `__gt__`, `__ge__`, `__eq__`
and `__ne__` (#236). -/
def BinOp.ofMethod : Name → Option BinOp
  | "__lt__" => some .lt
  | "__le__" => some .le
  | "__gt__" => some .gt
  | "__ge__" => some .ge
  | "__eq__" => some .eq
  | "__ne__" => some .ne
  | _ => none

/-- The integer function of an arithmetic operator, before any wrapping to
a machine width; `none` for the others. `//` and `%` round toward negative
infinity and give `0` for a zero divisor, as Mojo defines them. The
checker folds constant indices with it and the interpreter computes with
it, so the two agree. -/
def BinOp.arith : BinOp → Option (Int → Int → Int)
  | .add => some (· + ·)
  | .sub => some (· - ·)
  | .mul => some (· * ·)
  | .floorDiv => some fun x y => if y == 0 then 0 else x.fdiv y
  | .mod => some fun x y => if y == 0 then 0 else x.fmod y
  | _ => none

/-- An integer wrapped to 64-bit two's complement. -/
def wrap (n : Int) : Int := (n + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

end MojoGrimoire.Core
