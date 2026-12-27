import MojoGrimoire.Core.Held
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Syntax
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Variant

/-!
The types of dictionaries and sets (#1770).

`Dict[K, V]` and `Set[T]` are structs named by the text of the type, like a
type of tuples, whose methods are written in the language itself
(`MojoGrimoire.Parse.DictSource`). A dictionary holds its pairs, each a
`DictEntry[K, V]`, and a set its elements, in a list in the order of the
slots of its hash table, in which they are copied and destroyed. A second
list holds the table (`MojoGrimoire.Interp.TableCalls`), whose operations are
calls that no program can write.
-/

namespace MojoGrimoire.Core

/-- The callee of the dictionary literal `{k₁: v₁, …}`, whose arguments are
all its keys and then all its values, in the order in which they are
evaluated, until their types give the literal's type. -/
def dictCall : Name := "$dict"

/-- The callee of `{e₁, …, eₙ}`, a set literal or, with no elements or where
another type is expected, a construction of that type. -/
def setCall : Name := "$setOf"

/-- The callee of `{e₁, …, eₙ}` as an argument of a call that has several declarations: the braces have no
type before one is chosen (#1917). -/
def openBracesCall : Name := "$openBraces"

/-- The arguments `args` of such a call. -/
def openBracesIn (args : List Expr) : List Expr :=
  args.map fun
    | .call f es => .call (if f == setCall then openBracesCall else f) es
    | e => e

/-- The callee of what braces with names stand for, once their type is known: its one argument is the
call of that type. As an argument of a call it is made late, as a conversion is (#1740). -/
def bracedCall : Name := "$braced"

/-- The call of a type that the braces `e` with names stand for. -/
def unbraced : Expr → Expr
  | .call "$braced" [e] => e
  | e => e

/-- The callee of `Set(…)` in a file that imports `Set`, until its arguments
give the type of the set. -/
def setTypeCall : Name := "$Set"

/-- The call that the braces around the keys `ks` with the values `vs`
stand for. -/
def bracesCall (ks vs : List Expr) : Expr :=
  if vs.isEmpty then .call setCall ks else .call dictCall (ks ++ vs)

/-- The callee of `a in b`, whose arguments are its operands, until the
type of `b` gives the method that it calls. -/
def inCall : Name := "$in"

/-- The callee of `a not in b`, which is `not (a in b)`. -/
def notInCall : Name := "$notin"

/-- The method that builds a type of dictionaries or of sets from a
literal. -/
def literalMethod : Name := "$literal"

/-- Whether `t` is the type of a function's `**k`, `StringDict[X]` (#1917). -/
def isKeywordDictTy : Ty → Bool
  | .struct s => s.startsWith "StringDict[" && s.endsWith "]"
  | _ => false

/-- Whether `t` is a type of dictionaries. -/
def isDictTy : Ty → Bool
  | .struct s => s.startsWith "Dict[" && (heldStruct s).endsWith "]" || isKeywordDictTy (.struct s)
  | _ => false

/-- Whether `t` is the type of what makes the hashers of a table (`hashBuilder`), as a program
writes it or as the struct that it names. -/
def isHashBuilder : Ty → Bool
  | .struct s => genericOf? s == some hashBuilder
  | .fn _ r _ => appliedGeneric? r == some hashBuilder
  | _ => false

/-- Whether `t` is a type of sets. -/
def isSetTy : Ty → Bool
  | .struct s => s.startsWith "Set[" && (heldStruct s).endsWith "]"
  | _ => false

/-- Whether `t` is a type of counters, which are dictionaries to `Int` with
other operators (#2061). -/
def isCounterTy : Ty → Bool
  | .struct s => genericOf? s == some "Counter"
  | _ => false

/-- The callee of `Counter(x, y)`, a counter whose type its arguments give. -/
def counterCall : Name := "$Counter"

/-- Whether `t` is a type of deques (#2061). -/
def isDequeTy : Ty → Bool
  | .struct s => genericOf? s == some "Deque"
  | _ => false

/-- Whether `t` is a type of deques or of linked lists, whose elements one list
holds in order (#2061). -/
def isSequenceTy : Ty → Bool
  | .struct s => genericOf? s == some "Deque" || genericOf? s == some "LinkedList"
  | _ => false

/-- Whether `t` is a type of sets of small numbers (#2061). -/
def isBitSetTy : Ty → Bool
  | .struct s => genericOf? s == some "BitSet"
  | _ => false

/-- The callee of `Deque(x, y)`, a deque whose type its arguments give. -/
def dequeCall : Name := "$Deque"

/-- The callee of `LinkedList(x, y)`, a linked list whose type its arguments
give. -/
def linkedListCall : Name := "$LinkedList"

/-- The callee of `BitSet(v)`, a set whose size a vector gives. -/
def bitSetCall : Name := "$BitSet"

/-- The callee of `Deque(elements=xs)`, a deque whose type a list gives. -/
def heldDequeCall : Name := "$DequeOf"

/-- The names of the arguments of a dictionary, a deque or a heap
made by keywords, with the values of those that are left out. -/
def sizeKeywords (g : Name) : List (Name × Expr) :=
  if g == "Deque" then [("capacity", .int 64), ("min_capacity", .int 64), ("maxlen", .int (-1)), ("shrink", .bool true)]
  else if g == "BinaryHeap" || g == "Dict" then [("capacity", .int 0)] else []

/-- The names of the arguments that the static method `m` of the generic type
`g` takes by keyword, in order, if it makes a value of them: `$sized` those of
`sizeKeywords`, `$holding` a list before them, and `$from` the entries of a
set of small numbers. -/
def makerNames (g m : Name) : Option (List Name) :=
  let sizes := (sizeKeywords g).map (·.1)
  if m == "$sized" then some sizes else if m == "$holding" then some ("elements" :: sizes)
  else if m == "$from" && g == "BitSet" then some ["resized_from"] else none

/-- What the callee `f` makes of arguments given by keyword: the text of the
type, and the names of the arguments in order. -/
def keywordMaker? (f : Name) : Option (String × List Name) := do
  if f == heldDequeCall then return ("Deque", ← makerNames "Deque" "$holding")
  let (s, m, _) ← calleeMethod f
  let g ← genericOf? s
  guard (["Dict", "Deque", "BinaryHeap", "BitSet"].contains g)
  pure (s, ← makerNames g m)

/-- The methods of a dictionary that copy or compare its pairs. -/
def copyingLookups : List Name :=
  ["find", "update", "__or__", "__ior__", "__eq__", "__ne__"]

/-- The methods of a set that take another, which need elements that can be
copied even where they copy none. -/
def copyingSets : List Name :=
  ["update", "union", "intersection", "difference", "symmetric_difference", "intersection_update",
   "difference_update", "symmetric_difference_update", "__or__", "__and__", "__sub__", "__xor__",
   "__ior__", "__iand__", "__isub__", "__ixor__", "__eq__", "__ne__", "__lt__", "__le__", "__gt__",
   "__ge__", "issubset", "issuperset", "isdisjoint"]

/-- The operators of a counter that make another one, which must be destroyed in the end. -/
def countingOperators : List Name := ["__add__", "__sub__", "__and__", "__or__", "__pos__", "__neg__"]

/-- The methods of a deque that copy its elements. -/
def copyingDeques : List Name :=
  ["peek", "peekleft", "__add__", "__iadd__", "__mul__", "__imul__"]

/-- The methods of `Dict` that may destroy a key or a value. A dictionary has none of them
when one of these cannot be destroyed (`MojoGrimoire.Parse.unmetEntryMethod?`). -/
def destroyingDictMethods : List Name :=
  ["__setitem__", "setdefault", "pop", "clear", "update", "__or__", "__ior__"]

/-- The methods of `Set` that may destroy an element, which a set has not when its elements cannot be destroyed (#2051):
those that compare two sets destroy none. -/
def destroyingSetMethods : List Name :=
  ["add", "clear", "remove", "discard"] ++ copyingSets.filter fun m =>
    !["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__", "issubset", "issuperset", "isdisjoint"].contains m

/-- The methods of a list, a deque or a linked list that search it for an element. -/
def searchMethods : List Name := ["__contains__", "count", "index"]

/-- Whether the type `t` is one of dictionaries, of sets or of deques that has
the method `m` only when what it holds can be copied, or one of places for a value
(`maybeOwner`) that has it only when the value can be lost or copied by its bytes. -/
def constrainedLookup (t : Ty) (m : Name) : Bool :=
  match t with
  | .struct s => s.startsWith "Dict[" && (copyingLookups.contains m || destroyingDictMethods.contains m) || s.startsWith "Set[" && copyingSets.contains m
    || s.startsWith "Counter[" && countingOperators.contains m || s.startsWith "Deque[" && copyingDeques.contains m || s.startsWith "MaybeUninit[" && (m == "write" || m == "copy")
  | _ => false

/-- Whether the type `t` has the method `m` only with a constraint on what it
holds: a comparison of tuples (#1332), one of variants for equality (#2059), the
methods of a dictionary or a set that copy or compare what is in it (#1770), the comparisons
of a shared owner and the management of memory (#1822), and those of a deque or a linked list, which it searches too. -/
def constrainedMethod (t : Ty) (m : Name) : Bool :=
  m == "into_managed" && (t matches .struct _) && genericOf? (match t with | .struct s => s | _ => "") == some allocationOwner ||
  isTupleTy t && (BinOp.ofMethod m).isSome || constrainedLookup t m ||
    isSequenceTy t &&
      (m == "__eq__" || m == "__ne__" || searchMethods.contains m) ||
    (isSharedOwner t || (match t with | .struct s => isVariantName s | _ => false)) && (m == "__eq__" || m == "__ne__")

/-- The hidden list of the pairs of a dictionary or the elements of a set. -/
def entriesField : Name := "$entries"

/-- What the name of the hidden variable starts with that shows the pairs of a dictionary to a loop over it. -/
def visitedName : Name := "$pairs"

/-- What the name of the hidden variable starts with that stands for the pair of a dictionary whose key or value
a loop over it visits. -/
def visitedPair : Name := "$pair:"

/-- The hidden list that holds the hash table. -/
def tableField : Name := "$table"

end MojoGrimoire.Core
