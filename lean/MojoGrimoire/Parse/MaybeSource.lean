import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.PointerOrigins
import MojoGrimoire.Parse.TypeConstants

/-!
A place for a value that may not be there (#1822), Mojo's `MaybeUninit`, from its text in the
language.

`MaybeUninit[T]()` is a place for a value of the type `T`, with none in it. Nothing in it says
whether a value is there: the program must know. So the place never destroys its value, and what is not read again
is lost. When the destruction of a `T` does something, the program must end each such place by a call.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The place for a value of the type `T`. -/
def maybeSource : String := "
struct Maybe:
    var _start: Pointer[T, MutUntrackedOrigin]

    def __init__(out self):
        self._start = Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)

    def __init__(out self, var value: T):
        self._start = Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)
        self._start.unsafe_write(value^)

    def unsafe_write(mut self, var value: T):
        self._start.unsafe_write(value^)

    def unsafe_assume_init(ref self) -> ref[self] T:
        return self._start[]

    def unsafe_assume_init(deinit self) -> T:
        var value = self._start._take()
        self._start._free()
        return value^

    def unsafe_ptr(ref self) -> Pointer[T, origin_of(self)]:
        return self._start._held()

    def unsafe_deinit(deinit self):
        self._start.unsafe_deinit_pointee()
        self._start._free()

    def unsafe_forget(deinit self):
        self._start._free()
"

/-- What makes a place whose bytes are all zero. -/
def zeroedMaybeSource : String := "
struct Maybe:
    @staticmethod
    def zeroed(out made: Maybe):
        made = Maybe()
        made._start._fill(0, 1)
"

/-- What a place has whose value ends without a trace: `write` loses the value that was there. -/
def lostMaybeSource : String := "
struct Maybe:
    def __deinit__(deinit self):
        self._start._free()

    def write(mut self, var value: T):
        self._start.unsafe_write(value^)
"

/-- What a place has whose value is copied by its bytes, whether it is there or not. -/
def copiedMaybeSource : String := "
struct Maybe:
    def __init__(out self, *, copy: Maybe):
        self._start = Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)
        self._start._copy(copy._start, 1)
"

/-- The struct of the places for a value of the type `t`, named `s`. -/
def maybeDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl := do
  let read := fromSource [("T", t), ("Maybe", .struct s), ("Self", .struct s)] []
  let parts := (tupleTypes? prog t).getD [t]
  let flag (m : Name) := parts.all fun u => triviallyFlag prog m (prog.structs.length + 20) u == some true
  let lost := flag "__unsafe_is_trivially_deinitable"
  let copied := flag "__unsafe_is_trivially_copyable"
  let sd ← joined ([maybeSource, zeroedMaybeSource].filterMap read ++ (if lost then (read lostMaybeSource).toList else []) ++
    (if copied then (read copiedMaybeSource).toList else []))
  let ends := if lost then read lostMaybeSource else none
  pure { sd with
    deinit := ends.bind (·.deinit)
    copying := if copied then .explicit else .none
    methods := sd.methods.map (FunDecl.origins prog)
    conformances := (if copied then ["Copyable"] else []) ++
      [if copied || flag "__unsafe_is_trivially_movable" then "Movable" else "not Movable", if lost then "Deinitable" else "not Deinitable"] }

end MojoGrimoire.Parse
