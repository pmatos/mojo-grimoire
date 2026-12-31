import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.StaticTuple
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.Library

/-!
The declarations of the types of static tuples (#2060).

The struct of `StaticTuple[T, n]` holds an array, and gives and takes an
element by its value. It is compared when its elements are, in the order of an array.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What each static tuple has: `V` stands for its type, `T` for that of an
element and `N` for their number. An element is stored as `stored` writes it. -/
def staticTupleSource (stored : String → String := id) : String := s!"
struct V(ImplicitlyCopyable, RegisterPassable, Sized):
    var _lanes: Array[T, N]

    def __getitem__(self, idx: Int) -> T:
        return self._lanes[idx]

    def __setitem__(mut self, idx: Int, value: T):
        self._lanes[idx] = {stored "value"}

    def __len__(self) -> Int:
        return N
"

/-- The comparison for equality. -/
def staticEqualSource : String := "
struct V:
    def __eq__(self, other: V) -> Bool:
        for i in range(N):
            if self._lanes[i] != other._lanes[i]:
                return False
        return True

    def __ne__(self, other: V) -> Bool:
        return not (self == other)
"

/-- The comparison of the order: the first place where one element is less than
the other decides. -/
def staticOrderSource : String :=
  let one (m body last : String) := s!"
    def {m}(self, other: V) -> Bool:
        for i in range(N):
            if self._lanes[i] < other._lanes[i]:
                return {body}
            if other._lanes[i] < self._lanes[i]:
                return not {body}
        return {last}
"
  "struct V:" ++ one "__lt__" "True" "False" ++ one "__le__" "True" "True" ++
    one "__gt__" "False" "False" ++ one "__ge__" "False" "True"

/-- The method that writes the elements in parentheses. -/
def staticWriterSource : String := "
struct V:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"(\")
        for i in range(N):
            if i != 0:
                writer._writeOne(\", \")
            writer._writeOne(self._lanes[i])
        writer._writeOne(\")\")
"

/-- The `Int` that a list of indices holds for the `Int` with the text `x`, where its
numbers are of the type `t`: it is stored as one of these. -/
def storedIndex (t : NumTy) (x : String) : String :=
  if t matches .int .int64 | .int .int then x else s!"Int({t.name}({x}))"

/-- The text of the element `x` of a list of indices of the type `t` as the list writes
it: 32 bits stand for a number with a sign. -/
def shownIndex (t : NumTy) (x : String) : String :=
  if t matches .int .uint32 then s!"Int(Int32({x}))" else x

/-- What a list of `N` indices, whose type is `V`, has beside the equality and the elements of a
static tuple. `W` is the static tuple of as many `Int`s. An order holds if it
does at every place, and an operator works place by place, on numbers of the type `k`. -/
def indexListSource (n : Nat) (k : NumTy) : String :=
  let order (m op : String) := s!"
    def {m}(self, rhs: V) -> Bool:
        for i in range(N):
            if not (self._lanes[i] {op} rhs._lanes[i]):
                return False
        return True
"
  let operator (m op : String) := s!"
    def {m}(self, rhs: V) -> V:
        var made = self
        for i in range(N):
            made._lanes[i] = {storedIndex k s!"self._lanes[i] {op} rhs._lanes[i]"}
        return made
"
  "struct V:" ++ order "__lt__" "<" ++ order "__le__" "<=" ++ order "__gt__" ">" ++ order "__ge__" ">=" ++
    operator "__add__" "+" ++ operator "__sub__" "-" ++ operator "__mul__" "*" ++ operator "__floordiv__" "//" ++ s!"
    def as_tuple(self) -> W:
        return W(self._lanes.copy())

    def flattened_length(self) -> Int:
        var length = 1
        for i in range(N):
            length *= self._lanes[i]
        return length

    def reverse(self) -> V:
        var made = self
        for i in range(N):
            made._lanes[i] = self._lanes[N - 1 - i]
        return made

    def get_row_major_strides(self) -> V:
        var made = self
        var stride = 1
        for i in range(N):
            made._lanes[N - 1 - i] = {storedIndex k "stride"}
            stride *= self._lanes[N - 1 - i]
        return made

    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"(\")
        for i in range(N):
            if i != 0:
                writer._writeOne(\", \")
            writer._writeOne({shownIndex k "self._lanes[i]"})
{if n == 1 then "        writer._writeOne(\",\")\n" else ""}        writer._writeOne(\")\")
"

/-- The struct of the lists of `n` indices of the type `k`, named `s`. No list has
numbers that are no integers. -/
def indexListDecl (s : Name) (n : Nat) (k : NumTy) : Option StructDecl := do
  let read := fromSource [("V", .struct s), ("T", .int), ("W", .struct (staticTupleName "Int" n))] [("N", toString n)]
  let sd ← joined ((read (staticTupleSource (storedIndex k))).toList ++ (read staticEqualSource).toList ++ (read (indexListSource n k)).toList)
  pure { sd with
    fieldwiseInit := true
    conformances := sd.conformances ++ ["TrivialRegisterPassable", "Equatable", "Comparable", "Hashable", "Writable"] }

/-- The number of the indices in a list of the type `t`, if it is one. -/
def indexCount? : Ty → Option Nat
  | .struct s => (indexType? s).map (·.1)
  | _ => none


/-- The expression `e`, an `Int`, as a list of indices of the type `t` holds it: the
number of the list's own type for it, as an `Int`. -/
def storedIn (t : Ty) (e : Expr) : Expr :=
  match indexType? (typeName t) with
  | some (_, .int .int64) | some (_, .int .int) | none => e
  | some (_, k) => .unary (.cast (.int .int)) (match e with
    | .int n => .num (.ofInt k n)
    | e => .unary (.cast k) e)

/-- The value `e` of the type `u` as a list of `n` indices, whose type is `t`:
a list literal, of which it takes the first `n` elements, or a tuple of `Int`s,
where another number of them is an error of the instantiation. -/
def indexListFrom (t : Ty) (n : Nat) (u : Ty) (e : Expr) : Option (Expr × Option Ty) := do
  let made (es : List Expr) := (Expr.call (typeName t) [.list (.array .int n) (es.map (storedIn t))], some t)
  match e, u with
  | .list _ es, _ =>
    guard (n ≤ es.length && (es.drop n).all (· matches .int _))
    pure (made (es.take n))
  | e, .struct s =>
    guard (isTupleName s)
    let k := (s.splitOn "Int").length - 1
    guard (s == tupleName (List.replicate k "Int"))
    if k != n then return (otherType t, some t)
    match e with
    | .call _ es => pure (made es)
    | .place p => pure (made ((List.range n).map fun i => .place (.field p (toString i))))
    | _ => none
  | _, _ => none

/-- The call of the function that converts the one value of `rs` to the numbers of the type `k`, as
`cast` does, when it is a list of indices. -/
def indexCast? (k : NumTy) (rs : List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  let [(e, some t)] := rs | none
  let (n, _) ← indexType? (typeName t)
  let to := Ty.struct (indexListName n (if k == .int .int64 then none else some (.num k)))
  pure (.call (functionName "indexCast" [Print.tyText t, Print.tyText to]) [e], some to)

/-- Whether an element of a static tuple may be of the type `t`: its values are
copied implicitly and, `fuel` types deep, held in registers. A type that is not
declared yet is one where the types it applies are. -/
def staticElement (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t =>
    let held : Bool := match t with
      | .struct s =>
        if s == staticName || isVectorName s || isStaticTupleName s then true else
        if isTupleName s || isOptionalName s then
          (findStruct prog s).all fun sd => sd.fields.all fun (f, u) => staticElement prog fuel (heldBy f u)
        else conformsTo prog t "RegisterPassable" || conformsTo prog t "TrivialRegisterPassable"
      | t => conformsTo prog t "RegisterPassable"
    held && (copyingOf prog t == .implicit || t matches .struct _ && isAppliedTy t)

/-- The struct of the static tuples of `n` elements of the type `t`, named
`s`. -/
def staticTupleDecl (prog : Program) (s : Name) (t : Ty) (n : Nat) : Option StructDecl := do
  let read := fromSource [("V", .struct s), ("T", t)] [("N", toString n)]
  let equal := t != .noneType && heldEquatable prog t
  let order := equal && conformsTo prog t "Comparable"
  let writes := heldPrintable prog t
  let sd ← joined ((read (staticTupleSource)).toList ++ (if equal then (read staticEqualSource).toList else []) ++
    (if order then (read staticOrderSource).toList else []) ++ (if writes then (read staticWriterSource).toList else []))
  pure { sd with
    fieldwiseInit := true
    conformances := sd.conformances ++ (if conformsTo prog t "TrivialRegisterPassable" then ["TrivialRegisterPassable"] else []) ++
      (if equal then ["Equatable"] else []) ++ (if order then ["Comparable"] else []) ++ (if writes then ["Writable"] else []) }

end MojoGrimoire.Parse
