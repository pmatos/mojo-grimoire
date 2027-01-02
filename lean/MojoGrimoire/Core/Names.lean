/-!
The names of the core calculus: those that a program writes, and those that the
specification makes from them for the declarations of an overloaded name.
-/

namespace MojoGrimoire.Core

/-- A name: of a variable, a field, a function, a method or a struct. -/
abbrev Name := String

/-- The first character of an ordinary identifier is a letter or underscore. -/
def Name.isStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- The remaining characters of an identifier may also be digits. -/
def Name.isContinue (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The character that stands for `c` in a name between backticks: `c` itself if it may continue a name
or is not ASCII, and otherwise one of Unicode's private characters. -/
def Name.hidden (c : Char) : Char :=
  if isContinue c || c.toNat ≥ 128 then c else Char.ofNat (0xE000 + c.toNat)

/-- The name `n` as a program that asks for it sees it: without backticks, and with the
characters that `Name.hidden` replaces. -/
def Name.shown (n : String) : String :=
  let plain (c : Char) : Char := if c.toNat ≥ 0xE000 && c.toNat < 0xE080 then Char.ofNat (c.toNat - 0xE000) else c
  if n.startsWith "`" then ((n.drop 1).dropEnd 1).toString.map plain else n

/-- The name `x`, made of others and of signs beside them. When one of these stands between backticks, all of it
does, so that it is one name in the text of a type. -/
def Name.joined (x : Name) : Name := if x.contains '`' then "`" ++ x.replace "`" "" ++ "`" else x

/-- The name between backticks that starts with `x` and that no program needs: it holds the character that
stands for a line break, which cannot stand between backticks. A program has it only if it writes that private
character itself (`Name.hidden`). -/
def Name.unwritten (x : String) : String := "`" ++ x ++ String.singleton (hidden '\n') ++ "`"

/-- How a name that only a text of the library has begins (`Name.ofLibrary`). -/
def Name.libraryMark : String := "`" ++ String.singleton (hidden (Char.ofNat 0))

/-- The name `x` where only a text of the library has it, so that a program may have an `x` of its own
beside it. It stands between backticks, after what `Name.hidden` gives for a character that no text has. -/
def Name.ofLibrary (x : Name) : Name := libraryMark ++ x ++ "`"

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

/-- The index in the internal name `n` of an overloaded declaration
(`overloadName`), if it has one. -/
def overloadIndex (n : Name) : Option Nat :=
  (n.drop ((baseName n).length + 1)).toString.toNat?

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
   "and", "or", "not", "True", "False"] ++ loopExits

/-- Whether `k` names the trait of a function type that is not `thin`: the
text of the type, `def(Int) -> Int` (#937). -/
def isFunctionTrait (k : Name) : Bool := k.startsWith "def("

/-- Whether `k` is the text of a function type with parameters in brackets or a `where` (#2504),
`def[n: Int](Int) -> Int`. -/
def isOpenFunction (k : Name) : Bool := k.startsWith "def["

/-- Whether the function type with the text `k` is `thin`: this word comes first after the
parentheses of its parameters. -/
def isThinText (k : Name) : Bool :=
  -- In a text, the last character matters: `\"` does not end it.
  let step := fun ((depth, text, after) : Nat × Option Char × Option (List Char)) (c : Char) =>
    if let some cs := after then (depth, text, some (c :: cs))
    else if let some last := text then
      (depth, if last == '\\' then some ' ' else if c == '"' then none else some c, none)
    else if c == '"' then (depth, some c, none)
    else if c == '(' || c == '[' then (depth + 1, none, none)
    else if c == ')' && depth == 1 then (0, none, some [])
    else if c == ')' || c == ']' then (depth - 1, none, none)
    else (depth, none, none)
  isOpenFunction k && ((k.toList.foldl step (0, none, none)).2.2.any fun cs =>
    (String.ofList cs.reverse).startsWith " thin")

/-- Nor is it one with parameters in brackets. -/
@[simp] theorem isOpenFunction_hidden (x : Name) : isOpenFunction ("$" ++ x) = false := by
  simp [isOpenFunction]

/-- The name of a hidden type is no function type. -/
@[simp] theorem isFunctionTrait_hidden (x : Name) : isFunctionTrait ("$" ++ x) = false := by
  simp [isFunctionTrait]

/-- Whether the name `n` is written between backticks, because it is no identifier or a
keyword (#1600). -/
def Name.isQuoted (n : Name) : Bool := n.startsWith "`"

/-- The name of a hidden type is not between backticks. -/
@[simp] theorem Name.isQuoted_hidden (x : Name) : Name.isQuoted ("$" ++ x) = false := by
  simp [Name.isQuoted]

/-- The names that a declared struct or trait may have: a non-keyword
identifier token, as after `struct`, or any name between backticks, or the text of a
function type, whose trait a program uses with no declaration. -/
def Name.isStructName (n : Name) : Bool :=
  isIdentifier n && !keywords.contains n || isQuoted n || isFunctionTrait n || isOpenFunction n

end MojoGrimoire.Core
