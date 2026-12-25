import MojoGrimoire.Core.Number
import MojoGrimoire.Core.Origin

/-!
The names, types, argument conventions and operators of the core calculus,
the subset of Mojo that Phase 1 models: structs and their methods, the
argument conventions, moves and copies, control flow, numbers, `Bool`,
`String`, lists, arrays and ranges (`docs/decisions/process.md`). They are the leaves of the abstract syntax,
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

/-- The character that stands for `c` in a name between backticks: `c` itself if it may continue a name
or is not ASCII, and otherwise one of Unicode's private characters. -/
def Name.hidden (c : Char) : Char :=
  if isContinue c || c.toNat ≥ 128 then c else Char.ofNat (0xE000 + c.toNat)

/-- The name `n` as a program that asks for it sees it: without backticks, and with the
characters that `Name.hidden` replaces. -/
def Name.shown (n : String) : String :=
  let plain (c : Char) : Char := if c.toNat ≥ 0xE000 && c.toNat < 0xE080 then Char.ofNat (c.toNat - 0xE000) else c
  if n.startsWith "`" then ((n.drop 1).dropEnd 1).toString.map plain else n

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
  isIdentifier n && !keywords.contains n || isQuoted n || isFunctionTrait n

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

/-- What a view may do to the elements it shows (#1225): `inferred` leaves
it to the place the view was taken from, `changing` is Mojo's
`Span[mut=True, …]`, and `reading` is `Span[mut=False, …]`. -/
inductive ViewAccess where
  | inferred
  | changing
  | reading
  deriving DecidableEq, Repr

/-- A list traversal borrows a list in either direction or takes
ownership and yields its elements in order (#1214). A view is Mojo's
`Span`: it borrows consecutive elements, which it can also index (#1225).
A pointer is Mojo's `Pointer`: the place of one value (#1822). `held k o` is a
view whose type names its origin, as that of a struct's field does,
`Span[T, Self.o]`: it is read as a view of the places of `o`, which it may
change as `k` says. -/
inductive ListTraversal where
  | forward
  | backward
  | consuming
  | view (access : ViewAccess)
  | pointer (kind : PointerKind) (origin : PointerOrigin)
  | held (kind : PointerKind) (origin : PointerOrigin)
  deriving DecidableEq, Repr

/-- What a function, or the type of one, says of its calls beside their
arguments and result: nothing (`plain`), that they may raise (`mayRaise`), or that they
follow the conventions of C, Mojo's `abi("C")` (#1907). A function with the
conventions of C cannot raise. `abi text` stands for an `abi` whose text names
no conventions, which a program cannot use. Mojo's own conventions,
`abi("Mojo")`, are those of every function without an `abi`. -/
inductive Effect where
  | plain
  | mayRaise
  | abiC
  | abi (text : String)
  deriving DecidableEq, Repr

/-- `true` is the effect of what may raise, and `false` none. -/
instance : Coe Bool Effect := ⟨fun raises => if raises then .mayRaise else .plain⟩

mutual
/-- The types of the core calculus. `num t` is a number type (`NumTy`),
Mojo's `Int` among them (`Ty.int`). `str text` is the type of a quoted
literal, Mojo's `StringLiteral["text"]`, which holds its text, and
`string` a stored `String` (#238). `noneType` is the type of a call that returns
nothing, Mojo's `None`. `list t` is Mojo's `List[t]`, whose length may
change, and `array t n` is Mojo's `Array[t, n]`, which holds exactly `n`
elements. `unknown` is no Mojo type: it stands for a type that the parser
leaves for inference, and stays where inference finds none (#131).
`listIter t traversal` yields elements of type `t` from a list (#1214), and
`listIter t (.view a)` is a view of such elements (#1225), and
`listIter t (.pointer k o)` a pointer to a value of type `t`, and
`listIter t (.held k o)` a view whose origin is `o` (#1822).
`fn ps r effect` is the type of a function used as a value, Mojo's
`def(ps) thin -> r`, with its effect (#418, #1907): a thin
function pointer, which captures nothing and which Mojo copies as it
copies an `Int`. -/
inductive Ty where
  | num (type : NumTy)
  | bool
  | str (text : String)
  | string
  | noneType
  | struct (name : Name)
  | list (elem : Ty)
  | listIter (elem : Ty) (traversal : ListTraversal)
  | array (elem : Ty) (size : Nat)
  | unknown
  | fn (params : FnParams) (result : Ty) (effect : Effect)
  deriving DecidableEq

/-- The parameters of a function type, in order: each with the name it
was written with, if any, its convention and its type. Mojo's function
types keep a parameter's name, `def(x: Int) thin -> Int`, which a call
by keyword and the merge of two function types read (#418). -/
inductive FnParams where
  | nil
  | cons (name : Option Name) (conv : Conv) (ty : Ty) (rest : FnParams)
  deriving DecidableEq
end

/-- Mojo's `Int`, the number type of the machine's signed word. -/
@[match_pattern] abbrev Ty.int : Ty := .num (.int .int)

mutual
/-- The type `t` as the Lean term that builds it, by structural recursion,
which a derived `Repr` of the two mutual types does not use. -/
def Ty.reprTerm : Ty → Std.Format
  | .int => "Ty.int"
  | .num t => "Ty.num (" ++ repr t ++ ")"
  | .bool => "Ty.bool"
  | .str text => "Ty.str " ++ repr text
  | .string => "Ty.string"
  | .noneType => "Ty.noneType"
  | .struct n => "Ty.struct " ++ repr n
  | .listIter t traversal => "Ty.listIter (" ++ Ty.reprTerm t ++ ") " ++ repr traversal
  | .list t => "Ty.list (" ++ Ty.reprTerm t ++ ")"
  | .array t n => "Ty.array (" ++ Ty.reprTerm t ++ ") " ++ repr n
  | .unknown => "Ty.unknown"
  | .fn ps r effect => "Ty.fn (" ++ FnParams.reprTerm ps ++ ") (" ++ Ty.reprTerm r ++ ") " ++ Repr.reprPrec effect max_prec

/-- The parameters `ps` as the Lean term that builds them. -/
def FnParams.reprTerm : FnParams → Std.Format
  | .nil => "FnParams.nil"
  | .cons n c t rest =>
    "FnParams.cons " ++ repr n ++ " " ++ repr c ++ " (" ++ Ty.reprTerm t ++ ") (" ++ FnParams.reprTerm rest ++ ")"
end

instance : Repr Ty := ⟨fun t _ => t.reprTerm⟩
instance : Repr FnParams := ⟨fun ps _ => ps.reprTerm⟩

/-- The type written as the name `x` where a variable of that name is in
scope, which hides the type there (#193): a struct that no program
declares, since no name of a program holds `$`. The checker rejects it as
`valueAsType`. -/
def hiddenTy (x : Name) : Ty := .struct ("$" ++ x)

/-- The type written as the integer literal `n`, a value where a type is
expected (#1596): hidden as a variable hides a type (`hiddenTy`), under a
name that starts with `#`, which no variable's name can. -/
def literalTy (n : Nat) : Ty := hiddenTy ("#" ++ toString n)

mutual
/-- The name that a variable hides in the type `t`, itself or through its
lists, arrays and function types (`hiddenTy`). -/
def Ty.hidden : Ty → Option Name
  | .struct s => if s.startsWith "$" then some (s.drop 1).toString else none
  | .list t | .listIter t _ | .array t _ => t.hidden
  | .fn ps r _ => ps.hidden <|> r.hidden
  | .num _ | .bool | .str _ | .string | .noneType | .unknown => none

/-- The first name that a variable hides in the types of the parameters
`ps`. -/
def FnParams.hidden : FnParams → Option Name
  | .nil => none
  | .cons _ _ t ps => t.hidden <|> ps.hidden
end

/-- Whether Mojo uses a value of type `t` by value where it would otherwise
use its location: a number, a `Bool`, `None`, a pointer or a function, which Mojo
copies when it is passed to a `read` parameter, and does not move with `^`
(#131, #418). -/
def Ty.byValue : Ty → Bool
  | .num _ | .bool | .noneType | .fn .. | .listIter _ (.pointer ..) | .listIter _ (.held ..) => true
  | _ => false

/-- The name of the last entry of the parameters of a function type whose errors have
a type of their own, `raises E` (#1918): the entry's type is that of the errors. No
program can write the name, and no call has an argument for it. -/
def raisesName : Name := "$raises"

/-- The parameters `ps` as a list of their names, conventions and types. -/
def FnParams.toList : FnParams → List (Option Name × Conv × Ty)
  | .nil => []
  | .cons x c t ps => if x == some raisesName then ps.toList else (x, c, t) :: ps.toList

/-- The parameters whose names, conventions and types are `l`, in order. -/
def FnParams.ofList : List (Option Name × Conv × Ty) → FnParams
  | [] => .nil
  | (x, c, t) :: l => .cons x c t (ofList l)

/-- The types of the parameters `ps`, in order, and then that of the errors, if they
have one. -/
def FnParams.types : FnParams → List Ty
  | .nil => []
  | .cons _ _ t ps => t :: ps.types

@[simp] theorem FnParams.types_nil : FnParams.nil.types = [] := rfl

@[simp] theorem FnParams.types_cons (x : Option Name) (c : Conv) (t : Ty) (ps : FnParams) :
    (FnParams.cons x c t ps).types = t :: ps.types := rfl

/-- The parameters of a function type hide no name exactly when none of
their types does. -/
theorem FnParams.hidden_eq_none_iff :
    ∀ ps : FnParams, ps.hidden = none ↔ ∀ t ∈ ps.types, t.hidden = none
  | .nil => by simp [FnParams.hidden]
  | .cons _ _ t ps => by simp [FnParams.hidden, FnParams.hidden_eq_none_iff ps]

mutual
/-- Induction on types, through the types of a function type's parameters
too: Lean's `induction` tactic takes no mutual type, and `induction t using
Ty.ind` takes this one. -/
theorem Ty.ind {motive : Ty → Prop} (num : ∀ t, motive (.num t)) (bool : motive .bool)
    (str : ∀ text, motive (.str text)) (string : motive .string)
    (noneType : motive .noneType) (struct : ∀ s, motive (.struct s))
    (list : ∀ t, motive t → motive (.list t))
    (listIter : ∀ t traversal, motive t → motive (.listIter t traversal))
    (array : ∀ t n, motive t → motive (.array t n)) (unknown : motive .unknown)
    (fn : ∀ ps r effect, (∀ t ∈ ps.types, motive t) → motive r → motive (.fn ps r effect)) :
    ∀ t, motive t
  | .num t => num t
  | .bool => bool
  | .str text => str text
  | .string => string
  | .noneType => noneType
  | .struct s => struct s
  | .list t => list t (Ty.ind num bool str string noneType struct list listIter array unknown fn t)
  | .listIter t traversal => listIter t traversal (Ty.ind num bool str string noneType struct list listIter array unknown fn t)
  | .array t n => array t n (Ty.ind num bool str string noneType struct list listIter array unknown fn t)
  | .unknown => unknown
  | .fn ps r effect => fn ps r effect (FnParams.ind num bool str string noneType struct list listIter array unknown fn ps)
      (Ty.ind num bool str string noneType struct list listIter array unknown fn r)
termination_by structural t => t

/-- The motive of `Ty.ind` holds for the type of every parameter of `ps`. -/
theorem FnParams.ind {motive : Ty → Prop} (num : ∀ t, motive (.num t)) (bool : motive .bool)
    (str : ∀ text, motive (.str text)) (string : motive .string)
    (noneType : motive .noneType) (struct : ∀ s, motive (.struct s))
    (list : ∀ t, motive t → motive (.list t))
    (listIter : ∀ t traversal, motive t → motive (.listIter t traversal))
    (array : ∀ t n, motive t → motive (.array t n)) (unknown : motive .unknown)
    (fn : ∀ ps r effect, (∀ t ∈ ps.types, motive t) → motive r → motive (.fn ps r effect)) :
    ∀ ps : FnParams, ∀ t ∈ ps.types, motive t
  | .nil => fun _ h => by simp at h
  | .cons _ _ u ps =>
    have hu := Ty.ind num bool str string noneType struct list listIter array unknown fn u
    have hps := FnParams.ind num bool str string noneType struct list listIter array unknown fn ps
    fun t h => by
      simp only [FnParams.types_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact hu
      · exact hps t h
termination_by structural ps => ps
end

/-- Whether `t` is a number type, whose values have one lane, `x[0]`. -/
def Ty.isNum (t : Ty) : Bool := t matches .num _

/-- The unary operators: `-e` and `+e` on a number, and `not e` on a
`Bool`, a number, a `String` or a list. `truth e` is the test of a number,
a `String` or a list by its `__bool__`, Mojo's `e.__bool__()`, which only
inference inserts, for an operand of `and` or `or` beside one of another
type, for the condition of an `if` or a loop (#187), and for `Bool(e)`.
`cast t e` is the explicit conversion `T(e)` to the number type `t`
(#1331), which inference makes of the call. -/
inductive UnOp where
  | neg
  | not
  | truth
  /-- Unary `~` (#978). Inference also inserts it for `not` on a
  struct whose `__bool__` gives no `Bool` (#420). -/
  | invert
  | pos
  | cast (type : NumTy)
  deriving DecidableEq, Repr

/-- Whether the operator computes a new number from its operand's value,
and so gives an array literal operand a type and no place: `-a`, `+a` and a
conversion `T(a)`. `not` and `~` take the operand as their method does. -/
def UnOp.isArithmetic : UnOp → Bool
  | .neg | .pos | .cast _ => true
  | .not | .truth | .invert => false

/-- The binary operators. `floorDiv` is Mojo's `//` and `div` its `/`. `and` and `or`
short-circuit, as in Mojo: the right operand is evaluated only when the left
one does not decide the result. -/
inductive BinOp where
  | add
  | sub
  | mul
  | matMul
  | floorDiv
  | mod
  | div
  | pow
  | bitAnd
  | bitOr
  | bitXor
  | shiftLeft
  | shiftRight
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

/-- Whether the operator is one of `&`, `|` and `^`, which `Bool` and the
boolean scalar have too. -/
def BinOp.isBitwise (op : BinOp) : Bool := op matches .bitAnd | .bitOr | .bitXor

/-- The operation on integers of an arithmetic or bitwise operator, but
for `/`, whose result on two integer literals is no integer. -/
def BinOp.intOp? : BinOp → Option IntOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .floorDiv => some .floorDiv
  | .mod => some .mod
  | .pow => some .pow
  | .bitAnd => some .bitAnd
  | .bitOr => some .bitOr
  | .bitXor => some .bitXor
  | .shiftLeft => some .shiftLeft
  | .shiftRight => some .shiftRight
  | _ => none

/-- The operation on floating-point numbers of an arithmetic operator, but
for a power, which has rules of its own. -/
def BinOp.floatOp? : BinOp → Option FloatOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .floorDiv => some .floorDiv
  | .mod => some .mod
  | _ => none

/-- The comparison of floating-point numbers that an operator is. -/
def BinOp.floatCmp? : BinOp → Option FloatCmp
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .eq => some .eq
  | .ne => some .ne
  | _ => none

/-- An integer wrapped to 64-bit two's complement. -/
def wrap (n : Int) : Int := (n + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

end MojoGrimoire.Core
