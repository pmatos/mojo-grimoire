import MojoGrimoire.Core.Held

/-!
The types of tuples (#1332).

`Tuple[A, B]` is a type for each list of element types. Its values are
those of a struct named by the text of the type, with a field for each
element, named by the element's index: `t[0]` is the field `0` of `t`.
Every such type that a program uses is declared beside the program's own
structs. No name of a program holds a bracket, and none starts with a
digit, so neither the types nor their fields meet a name of the program's.

A type is written `Tuple[...]` before its arguments are known to be types,
so it stands as an applied type first (`appliedTy`), whose arguments are
read, renamed and hidden as those of any other type.
-/

namespace MojoGrimoire.Core

/-- The name that marks the application of the generic type `g`
(`appliedTy`), which no program can write. -/
def appliedMark (g : Name) : Name := "$" ++ g ++ "[]"

/-- What the tuple of types `(A, B)` is read as applied, where a type is
expected: it is a value, and never a type. -/
def tupleOfTypes : Name := ""

/-- The generic type `g` of the prelude applied to `args`, as a program
writes it, before the arguments are found to be types. -/
def appliedTy (g : Name) (args : List Ty) : Ty :=
  .fn (.ofList (args.map (none, .read, ·))) (.struct (appliedMark g)) .plain

/-- The generic type whose application `r` marks, if any (`appliedMark`). -/
def appliedGeneric? : Ty → Option Name
  | .struct s => if s.startsWith "$" && s.endsWith "[]" then some ((s.drop 1).dropEnd 2).toString else none
  | _ => none

/-- The name of the type of tuples whose elements have the types written
`args`: `Tuple[Int, Bool]`. -/
def tupleName (args : List String) : Name := "Tuple[" ++ ", ".intercalate args ++ "]"

/-- The callee of the tuple literal `(e₁, …, eₙ)`, whose arguments are its
elements, until the types of the elements give its type. -/
def tupleCall : Name := "$tuple"

/-- The callee whose call, with no arguments, is the value of an element
of a tuple that a program writes as `None`. -/
def noneCall : Name := "$none"

/-- Whether `s` names a type of tuples (`tupleName`), and not a method of
one, `Tuple[Int].__len__`. -/
def isTupleName (s : Name) : Bool := s.startsWith "Tuple[" && (heldStruct s).endsWith "]"

/-- Whether `t` is a type of tuples (`tupleName`). -/
def isTupleTy : Ty → Bool
  | .struct s => isTupleName s
  | _ => false

/-- The index that the field `f` of a tuple stands for: `t[1]` is the field
`1`, and `t[-1]`, which no tuple has, the field `-1`. -/
def tupleIndex? (f : Name) : Option Int :=
  if f.startsWith "-" || (f.toList.head?.any Char.isDigit) then f.toInt? else none

/-- Whether the field `f` is an element of a tuple. -/
def isElementField (f : Name) : Bool := (tupleIndex? f).isSome

/-- The hidden variable that stands for the tuple which `var a, b = e`,
`a, b = e` or `for a, b in xs` takes apart. -/
def unpackName : Name := "$unpack"

/-- Whether `x` is the hidden variable of a tuple taken apart. -/
def isUnpacked (x : Name) : Bool := x.startsWith unpackName

/-- The hidden variable that stands for the sequence which `var [a, b] = e`,
`[a, b] = e` or `for [a, b] in xs` takes apart (#1810). -/
def sequenceName : Name := "$unlist"

/-- Whether `x` is the hidden variable of a sequence taken apart. -/
def isHeldSequence (x : Name) : Bool := x.startsWith sequenceName

/-- The hidden variable that stands in a `for` for an error that the length of a sequence
raises where none may be raised. -/
def unraisedName : Name := "$unraised"

/-- The hidden variable for the part `i` of the pattern whose own is `h`: one
that starts with `mark`. -/
def nestedName (mark h : Name) (i : Nat) : Name :=
  let path := (h.dropPrefix? unpackName <|> h.dropPrefix? sequenceName).elim h (·.toString)
  mark ++ path ++ "." ++ toString i

/-- The hidden variable of a tuple `x` that is a value of its own, whose
elements move out of it one by one. -/
def ownedUnpack (x : Name) : Name := x ++ "^"

/-- The start of the names of the hidden variables for a value that a case of
a `match` takes apart, and for its parts that no name stands for (#1810). -/
def takenMark : Name := "$taken"

/-- The hidden variable, the `n`th, that stands for the whole value that a
case takes apart. It is that value under another name, so nothing moves. -/
def takenWhole (n : Nat) : Name := takenMark ++ "*" ++ toString n ++ "^"

/-- The hidden variable, the `n`th, that a part of such a value moves to. -/
def takenName (n : Nat) : Name := takenMark ++ "." ++ toString n ++ "^"

/-- Whether `x` is the hidden variable of `takenWhole`. -/
def isTakenWhole (x : Name) : Bool := x.startsWith (takenMark ++ "*")

/-- Whether `x` is a value whose elements move out: a tuple that is unpacked
(`ownedUnpack`), or a value that a case takes apart (`takenMark`). Each
of them is then a part of its own, as the field of a struct is. -/
def movesApart (x : Name) : Bool := x.endsWith "^" && (isUnpacked x || x.startsWith takenMark)

/-- Whether a value of the struct `s` may end when some of its parts have moved out: a tuple, and an entry of
a dictionary, which `movesApart` in the function that ends the dictionary (#2051). -/
def losesParts (s : Name) : Bool := isTupleName s || s.startsWith "DictEntry["

end MojoGrimoire.Core
