import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.PointerOrigins

/-!
The type `Atomic[T]` of `std.atomic` (#1906), from a text in the language
itself: a struct with one field, which moves and does not copy.

A program here has one thread, so an operation is a plain read and write of
the field. Each operation but `+=` and `-=` has a second form in the library,
on a pointer to a number, which the name of the type calls,
`Atomic[T].load(p)`. Such a call is one of a method of its own, whose name no
program can write (`pointedForm`). Among the methods of a value stands one
with a type that no program can name instead, so that a call that does not fit
fails as a call of an overloaded method does.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What every `Atomic` has: `T` stands for the type of its value and `Cell`
for the type itself. -/
def atomicSource : String := "
struct Cell:
    var _held: T

    def __init__(out self, var value: T):
        self._held = value^
"

/-- The operations of an `Atomic` of numbers. `max` and `min` lose a NaN, and
of two equal numbers take the argument. `SAME` compares two numbers by their
bits, and `Other` is the type that no program can name. -/
def atomicNumberSource : String := "
struct Cell:
    def load(self) -> T:
        Enter(ORDER, 1, self._held)
        var held = self._held
        Leave(ORDER, 0, self._held)
        return held

    def load(self, ptr: Other) -> T:
        return self._held

    def store(mut self, value: T):
        Enter(ORDER, 0, self._held)
        self._held = value
        Leave(ORDER, 1, self._held)

    def store(mut self, ptr: Other, value: T):
        self._held = value

    def fetch_add(mut self, rhs: T) -> T:
        Enter(ORDER, 1, self._held)
        var before = self._held
        self._held = before + rhs
        Leave(ORDER, 2, self._held)
        return before

    def fetch_add(mut self, ptr: Other, rhs: T) -> T:
        return rhs

    def fetch_sub(mut self, rhs: T) -> T:
        Enter(ORDER, 1, self._held)
        var before = self._held
        self._held = before - rhs
        Leave(ORDER, 2, self._held)
        return before

    def fetch_sub(mut self, ptr: Other, rhs: T) -> T:
        return rhs

    def __iadd__(mut self, rhs: T):
        Enter(ORDER, 1, self._held)
        self._held = self._held + rhs
        Leave(ORDER, 2, self._held)

    def __isub__(mut self, rhs: T):
        Enter(ORDER, 1, self._held)
        self._held = self._held - rhs
        Leave(ORDER, 2, self._held)

    def max(mut self, rhs: T):
        Enter(ORDER, 1, self._held)
        if self._held != self._held or rhs >= self._held:
            self._held = rhs
        Leave(ORDER, 2, self._held)

    def max(mut self, ptr: Other, rhs: T):
        self._held = rhs

    def min(mut self, rhs: T):
        Enter(ORDER, 1, self._held)
        if self._held != self._held or rhs <= self._held:
            self._held = rhs
        Leave(ORDER, 2, self._held)

    def min(mut self, ptr: Other, rhs: T):
        self._held = rhs

    def compare_exchange(mut self, mut expected: T, desired: T) -> Bool:
        Enter(ORDER, 1, self._held)
        var held = self._held
        if SAME:
            self._held = desired
            Leave(ORDER, 2, self._held)
            return True
        Leave(ORDER, 0, self._held)
        expected = held
        return False

    def compare_exchange(mut self, ptr: Other, mut expected: T, desired: T) -> Bool:
        return False
"

/-- The operations that the name of the type calls, on a pointer to a number or
on an `Atomic`. The number behind the pointer need not be in an `Atomic`.
`fetch_sub` has no form on a pointer. -/
def atomicPointedSource : String := "
struct Cell:
    @staticmethod
    def _load(ptr: Pointer[T, _]) -> T:
        Enter(ORDER, 1, ptr[])
        var held = ptr[]
        Leave(ORDER, 0, ptr[])
        return held

    @staticmethod
    def _load(cell: Cell) -> T:
        return cell.load()

    @staticmethod
    def _store(ptr: MutPointer[T, _], value: T):
        Enter(ORDER, 0, ptr[])
        ptr[] = value
        Leave(ORDER, 1, ptr[])

    @staticmethod
    def _store(mut cell: Cell, value: T):
        cell.store(value)

    @staticmethod
    def _fetch_add(ptr: MutPointer[T, _], rhs: T) -> T:
        Enter(ORDER, 1, ptr[])
        var before = ptr[]
        ptr[] = before + rhs
        Leave(ORDER, 2, ptr[])
        return before

    @staticmethod
    def _fetch_add(mut cell: Cell, rhs: T) -> T:
        return cell.fetch_add(rhs)

    @staticmethod
    def _fetch_sub(mut cell: Cell, rhs: T) -> T:
        return cell.fetch_sub(rhs)

    @staticmethod
    def _max(ptr: MutPointer[T, _], rhs: T):
        Enter(ORDER, 1, ptr[])
        if ptr[] != ptr[] or rhs >= ptr[]:
            ptr[] = rhs
        Leave(ORDER, 2, ptr[])

    @staticmethod
    def _max(mut cell: Cell, rhs: T):
        cell.max(rhs)

    @staticmethod
    def _min(ptr: MutPointer[T, _], rhs: T):
        Enter(ORDER, 1, ptr[])
        if ptr[] != ptr[] or rhs <= ptr[]:
            ptr[] = rhs
        Leave(ORDER, 2, ptr[])

    @staticmethod
    def _min(mut cell: Cell, rhs: T):
        cell.min(rhs)

    @staticmethod
    def _compare_exchange(ptr: MutPointer[T, _], mut expected: T, desired: T) -> Bool:
        Enter(ORDER, 1, ptr[])
        var held = ptr[]
        if SAME:
            ptr[] = desired
            Leave(ORDER, 2, ptr[])
            return True
        Leave(ORDER, 0, ptr[])
        expected = held
        return False

    @staticmethod
    def _compare_exchange(mut cell: Cell, mut expected: T, desired: T) -> Bool:
        return cell.compare_exchange(expected, desired)
"

/-- The operations of an `Atomic` whose value is no number: each has two forms
that no call fits. -/
def atomicOtherSource : String :=
  let forms (m : String) := ["Other", "List[Other]"].map fun t => s!"    def {m}(self, ptr: {t}):\n        pass\n\n"
  "\nstruct Cell:\n" ++ String.join (atomicOperations.flatMap forms)

/-- Whether the numbers `held` and `expected` have the same bits: a NaN has
those of a NaN, and a zero with a sign not those of one without. -/
def sameBits (float : Bool) : String :=
  if float then
    "held == expected and (held != 0 or 1 / held == 1 / expected) or held != held and expected != expected"
  else "held == expected"

/-- The variable that holds the ordering in the forms of the operations that
take one, which no program can write. -/
def orderVariable : Name := "$order"

/-- The operation `fd`, whose text names its ordering `ORDER`, as the form that
takes the number of its ordering (#2069). -/
def withOrdering (fd : FunDecl) : Option FunDecl :=
  match fd.params, fd.body with
  | self :: ps, .expr (.call _ (.place (.var "ORDER") :: _)) :: _ =>
    if !atomicOperations.contains fd.name then none else
      let named (e : Expr) := if e == .place (.var "ORDER") then .place (.var orderVariable) else e
      some (FunDecl.mapIn id named { fd with
        name := orderedForm fd.name, params := self :: ⟨.read, orderVariable, .int⟩ :: ps })
  | _, _ => none

/-- The operation `fd` of `atomicPointedSource`, whose text names its ordering
`ORDER`, as the form that takes the number of its ordering first. On an `Atomic`
it calls the operation of that with the same ordering. -/
def withPointedOrdering (fd : FunDecl) : FunDecl :=
  let order : Expr := .place (.var orderVariable)
  let named (e : Expr) : Expr := match e with
    | .place (.var "ORDER") => order
    | .method (.var "cell") m args => .method (.var "cell") (orderedForm m) (order :: args)
    | e => e
  FunDecl.mapIn id named { fd with
    name := orderedForm fd.name, params := ⟨.read, orderVariable, .int⟩ :: fd.params }

/-- The struct, named `s`, of the atomic values of the type `t`. -/
def atomicDecl (s : Name) (t : Ty) : Option StructDecl := do
  let number := match t with
    | .num k => k
    | _ => .int .int
  let read (order : String) := fromSource [("T", t), ("Cell", .struct s), ("Other", .struct hasherName),
    ("Enter", .struct (numberCallee "enter" number)), ("Leave", .struct (numberCallee "leave" number))]
    [("SAME", sameBits (t matches .num (.float _))), ("ORDER", order)]
  let sd ← read "4" atomicSource
  let numbers := t matches .num (.int _) | .num (.float _)
  let parts := (if numbers then [atomicNumberSource, atomicPointedSource] else [atomicOtherSource]).filterMap (read "4")
  let ordered := ((read "ORDER" atomicNumberSource).map (·.methods.filterMap withOrdering)).getD []
  let pointed := (read "ORDER" atomicPointedSource).map fun part => { part with
    methods := part.methods.map withPointedOrdering, statics := part.statics.map orderedForm }
  let sd ← joined ({ sd with methods := [], statics := [] } :: parts ++ if numbers then pointed.toList else [])
  let methods := (sd.methods ++ if numbers then ordered else []).map (FunDecl.origins { structs := [], funs := [] })
  pure { sd with copying := .none, methods, conformances := ["Movable", "Deinitable"] }

end MojoGrimoire.Parse
