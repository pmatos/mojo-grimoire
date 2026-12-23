import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Parse.Library

/-!
The type `Atomic[T]` of `std.atomic` (#1906), from a text in the language
itself: a struct with one field, which moves and does not copy.

A program here has one thread, so an operation is a plain read and write of
the field. Each operation but `+=` and `-=` has a second form in the library,
on a pointer to a number. The text declares one with a type that no program
can name, so that a call that fits neither fails as a call of an overloaded
method does.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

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

/-- The operations of an `Atomic` whose value is no number: each has two forms
that no call fits. -/
def atomicOtherSource : String :=
  let forms (m : String) := ["Other", "List[Other]"].map fun t => s!"    def {m}(self, ptr: {t}):\n        pass\n\n"
  "\nstruct Cell:\n" ++ String.join (["load", "store", "fetch_add", "fetch_sub", "max", "min", "compare_exchange"].flatMap forms)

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
  let methods := ((read (if numbers then atomicNumberSource else atomicOtherSource)).map (·.methods)).getD []
  pure { sd with copying := .none, methods, conformances := ["Movable", "Deinitable"] }

end MojoGrimoire.Parse
