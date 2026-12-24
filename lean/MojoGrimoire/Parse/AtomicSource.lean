import MojoGrimoire.Check.StructResolution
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
        return self._held

    def load(self, ptr: Other) -> T:
        return self._held

    def store(mut self, value: T):
        self._held = value

    def store(mut self, ptr: Other, value: T):
        self._held = value

    def fetch_add(mut self, rhs: T) -> T:
        var before = self._held
        self._held = before + rhs
        return before

    def fetch_add(mut self, ptr: Other, rhs: T) -> T:
        return rhs

    def fetch_sub(mut self, rhs: T) -> T:
        var before = self._held
        self._held = before - rhs
        return before

    def fetch_sub(mut self, ptr: Other, rhs: T) -> T:
        return rhs

    def __iadd__(mut self, rhs: T):
        self._held = self._held + rhs

    def __isub__(mut self, rhs: T):
        self._held = self._held - rhs

    def max(mut self, rhs: T):
        if self._held != self._held or rhs >= self._held:
            self._held = rhs

    def max(mut self, ptr: Other, rhs: T):
        self._held = rhs

    def min(mut self, rhs: T):
        if self._held != self._held or rhs <= self._held:
            self._held = rhs

    def min(mut self, ptr: Other, rhs: T):
        self._held = rhs

    def compare_exchange(mut self, mut expected: T, desired: T) -> Bool:
        var held = self._held
        if SAME:
            self._held = desired
            return True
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
        return ptr[]

    @staticmethod
    def _load(cell: Cell) -> T:
        return cell.load()

    @staticmethod
    def _store(ptr: MutPointer[T, _], value: T):
        ptr[] = value

    @staticmethod
    def _store(mut cell: Cell, value: T):
        cell.store(value)

    @staticmethod
    def _fetch_add(ptr: MutPointer[T, _], rhs: T) -> T:
        var before = ptr[]
        ptr[] = before + rhs
        return before

    @staticmethod
    def _fetch_add(mut cell: Cell, rhs: T) -> T:
        return cell.fetch_add(rhs)

    @staticmethod
    def _fetch_sub(mut cell: Cell, rhs: T) -> T:
        return cell.fetch_sub(rhs)

    @staticmethod
    def _max(ptr: MutPointer[T, _], rhs: T):
        if ptr[] != ptr[] or rhs >= ptr[]:
            ptr[] = rhs

    @staticmethod
    def _max(mut cell: Cell, rhs: T):
        cell.max(rhs)

    @staticmethod
    def _min(ptr: MutPointer[T, _], rhs: T):
        if ptr[] != ptr[] or rhs <= ptr[]:
            ptr[] = rhs

    @staticmethod
    def _min(mut cell: Cell, rhs: T):
        cell.min(rhs)

    @staticmethod
    def _compare_exchange(ptr: MutPointer[T, _], mut expected: T, desired: T) -> Bool:
        var held = ptr[]
        if SAME:
            ptr[] = desired
            return True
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

/-- The struct, named `s`, of the atomic values of the type `t`. -/
def atomicDecl (s : Name) (t : Ty) : Option StructDecl := do
  let read := fromSource [("T", t), ("Cell", .struct s), ("Other", .struct hasherName)]
    [("SAME", sameBits (t matches .num (.float _)))]
  let sd ← read atomicSource
  let numbers := t matches .num (.int _) | .num (.float _)
  let parts := (if numbers then [atomicNumberSource, atomicPointedSource] else [atomicOtherSource]).filterMap read
  let sd ← joined ({ sd with methods := [], statics := [] } :: parts)
  let methods := sd.methods.map (FunDecl.origins { structs := [], funs := [] })
  pure { sd with copying := .none, methods, conformances := ["Movable", "Deinitable"] }

end MojoGrimoire.Parse
